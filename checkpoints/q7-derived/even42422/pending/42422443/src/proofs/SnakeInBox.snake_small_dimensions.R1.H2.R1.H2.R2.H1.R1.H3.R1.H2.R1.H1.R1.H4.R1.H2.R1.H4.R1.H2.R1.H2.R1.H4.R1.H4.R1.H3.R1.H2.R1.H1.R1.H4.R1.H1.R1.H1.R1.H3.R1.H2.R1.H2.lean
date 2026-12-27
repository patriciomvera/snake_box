import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 93469628776486) (lf 57349)) (node (lf 127005875364007) (lf 1135024766928781398) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908873) (lf 927833890268758056) (lf 1908873) (lf 1908873)) (node (lf 15772246187) (lf 120959097602084) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 756694357259911184) (lf 120959567364166) (lf 11342585993)) (node (lf 1071961176664260774) (lf 7822257235954015617040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 1135001672419835948) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 1098983324787834936) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 9003002008747719229510) (lf 14161240211)) (node (lf 101717107957911) (lf 1080963973643681816) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 1135007169977778230) (lf 138003542139035) (lf 138003542139035)) (node (lf 68726792364093) (lf 828737101985251336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361557) (lf 878304194132918326) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860085) (lf 8855274910680699322396) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 105015306608690) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 7748461254658811691028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3375457) (lf 882796790993616934) (lf 1335435)) (node (lf 57727112224777) (lf 702640708586242064) (lf 57727112224777) (lf 57727112224777)) (node (lf 893003) (lf 6862999537914772619308) (lf 893003) (lf 893003)) (node (lf 1135039063399416036) (lf 909832139498405930) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537279627) (lf 107212048171024) (lf 134156257230956) (lf 10537279627)) (node (lf 133602810945683) (lf 963849491537641488) (lf 133602810945683) (lf 133602810945683)) (node (lf 14832804051) (lf 837768493180338228) (lf 14832804051) (lf 14832804051)) (node (lf 134706483601589) (lf 945863686705791044) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136348821) (lf 1080956280485314600) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 1080981565829988376) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1135009369001033786) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 115457848393736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614215221262) (lf 927843788759089210) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 963856088607408156) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 882810539452432392) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 9002956945263654748180) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3285391) (lf 111062083518506) (lf 1613957)) (node (lf 102816082665643) (lf 7822122127965194256400) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717199) (lf 837764092986343468) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 13289119814) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239499) (lf 107214866432024) (lf 7453367412465659838520) (lf 3154239499)) (node (lf 33538661834773) (lf 981870486713761816) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330671253) (lf 8855392017465150701620) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1062958376529264710) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 107213927219244) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 9297915703657241051164) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666338460) (lf 131949449314368) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105567) (lf 9932406804) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 116559171977280) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 7895981175048344272936) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 12819005460) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 14093533220) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 129754720993336) (lf 13356032135)) (node (lf 59927477723173) (lf 7600833256674315042832) (lf 59927477723173) (lf 59927477723173)) (node (lf 7584096273) (lf 927836087681400876) (lf 7584096273) (lf 7584096273)) (node (lf 140753663541480) (lf 105015306321970) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956873) (lf 878294296783290396) (lf 1098986069003108412) (lf 9731956873)) (node (lf 134702322573461) (lf 94562295316504) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650839) (lf 837769592691966006) (lf 16577650839) (lf 16577650839)) (node (lf 8255135803) (lf 1044956066809110620) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 6862999529118679597084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 981902372954128470) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 101165002326036) (lf 8658034801) (lf 8658034801))) (node (node (lf 88253503491431971867082756) (lf 1080977173353726030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 819747499211669544) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 1098983322371915796) (lf 15638241449) (lf 15638241449)) (node (lf 3350935) (lf 107756703416356) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 11140562982) (lf 155655)) (node (lf 8486285992611741450374) (lf 1135026963804553306) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181295691) (lf 954855488033030184) (lf 7181295691) (lf 7181295691)) (node (lf 8389501035) (lf 129755190755364) (lf 8389501035) (lf 8389501035))) (node (node (lf 2885902347) (lf 878300893047848976) (lf 115462277578826) (lf 2885902347)) (node (lf 1466419) (lf 954842291477413904) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 927837187193028654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 108858027065404) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 1080971123422527516) (lf 9003074078436385194076) (lf 29139004497941)) (node (lf 135802102669463) (lf 102262634922008) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 981886979388473402) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1044909887320260616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 954870335600754742) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977645) (lf 954848888547180572) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 129755190755423) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 9002839851673342902292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7748515307749944885286) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 79169132363792) (lf 128104447402121) (lf 128104447402121)) (node (lf 761925) (lf 7896017206044386557996) (lf 761925) (lf 761925)) (node (lf 1135037413930598572) (lf 1062954526829281322) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11611021445) (lf 107212048367632) (lf 8117450195821876772914) (lf 11611021445)) (node (lf 133603213598867) (lf 9298140877041540218896) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 927840484519837748) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 1044942878508122180) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087519248530) (lf 810742501865848876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558553) (lf 8053850136) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1080977167783411776) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 134149546344456) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 963872585778118714) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 9298140883638609985564) (lf 1564859) (lf 1564859)) (node (lf 1099008067021611204) (lf 909832137216704520) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522847) (lf 11140382756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 134151828045866) (lf 1543577607)) (node (lf 129205167038635) (lf 6346436645261274316816) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071978770998050958) (lf 837764095133827116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 14094426194) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 116561319460888) (lf 8707746009480191049784) (lf 11745239183)) (node (lf 64324987412501) (lf 774711497837576216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 963869284357554228) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1044946177043005514) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428900450345598996) (lf 1135001675037114412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717040857256) (lf 774704902110019612) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826911) (lf 963883576398102606) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 882786895388770324) (lf 2056415) (lf 2056415))) (node (node (lf 6509830161) (lf 13087014976) (lf 6509830161) (lf 6509830161)) (node (lf 6778691653) (lf 774711502937882664) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 81370236289044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 16375513124) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541129293831) (lf 3506557) (lf 13556596796) (lf 22541129293831)) (node (lf 15839109290) (lf 6862999522521609830416) (lf 15839109290) (lf 15839109290)) (node (lf 63228026200147) (lf 954857685445673004) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 945860937054306354) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 810737553593761820) (lf 990907372917112892) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1135001672419213336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761493) (lf 100062001102902) (lf 1761493) (lf 1761493)) (node (lf 16980598971) (lf 1062977068226936936) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 927848737702264884) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 810733701276532764) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1080981566367072342) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 111060607123476) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274414894044026257412) (lf 981901280086278228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 837761896110571560) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 778276) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 134148203708452) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 120957419880486) (lf 1204357)) (node (lf 31338833174565) (lf 10939727968) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 9298140890235679752232) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630956) (lf 882796792805621798) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269899) (lf 107212047908880) (lf 120960372670546) (lf 1269899)) (node (lf 92487031319406406334308386) (lf 1134986279256588304) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995624981) (lf 95665565466670) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 127556167467068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83417800140907063963435012) (lf 1135014318951071772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 131948912050200) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555817045) (lf 1135009369000771642) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 747672308961034248) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270363) (lf 100066497658934) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 1134992876326354972) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 105012487553032) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 990873288056471572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 8707773021182350671910) (lf 4630585349)) (node (lf 127554691580040) (lf 79172890460176) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 810742498980167724) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 12819300408) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571773572) (lf 107213658325016) (lf 9003056040948131495986) (lf 85771571773572)) (node (lf 8929061900174174208146) (lf 1080943083460100112) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704470319253) (lf 98964100087860) (lf 134704470319253) (lf 134704470319253)) (node (lf 1103514964915290292) (lf 1098986074036666436) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 107213926957100) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 6641584557038233780252) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820701) (lf 1135023662652096576) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 7231952413996934955016) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 107214866743354) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1080949680529866780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1044940126038065160) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 1044926379994693668) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 129754318340146) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 7600815242275805528080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 925775) (lf 927836086473326636) (lf 925775) (lf 925775)) (node (lf 7584194665) (lf 14967079004) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222791) (lf 10939531288) (lf 8560235107285029503032) (lf 11745222791)) (node (lf 64325255864357) (lf 927833887449874456) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 9298140896832749518900) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515496) (lf 1098989372571549770) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 954870335063883822) (lf 1269787) (lf 1269787)) (node (lf 12416630952) (lf 8043555121041219354652) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 113257751511118) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 1044916484390027284) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 13087211584) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 810740296198815784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004648) (lf 891794096455729172) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424567) (lf 909824986230177828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421958) (lf 3408255) (lf 16375513148) (lf 9740061028098951421958)) (node (lf 61026049777679) (lf 810727104206766096) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438020456222074355730) (lf 9298122878036193493036) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 1098983324385181746) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 837759151358033948) (lf 8117477227315245695044) (lf 5570453523)) (node (lf 1499191) (lf 98960341893144) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 8855364996966898057270) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250171) (lf 666607514057605128) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025429) (lf 98966986031156) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004372998013082) (lf 6863008536317934354460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 1135026961187274842) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 129752305074196) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 1080980471888609364) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630405) (lf 954855485616947240) (lf 1630405) (lf 1630405)) (node (lf 16040960235) (lf 107764957872164) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 1098986069003108388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 7453286337776762372134) (lf 1204359)) (node (lf 57728185999399) (lf 131952335061104) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 1080956277599633448) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 860288695306485802) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 963859940119330832) (lf 129757136912476) (lf 13624270987)) (node (lf 100617462112403) (lf 927820696129224720) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045637) (lf 9297978767246163886132) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434528969722038816768052) (lf 891820491177246788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108525670547) (lf 107213658521640) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 113257751363608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 9298113878533520130106) (lf 6241869909) (lf 6241869909)) (node (lf 141304224653533) (lf 101164197019656) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221207) (lf 107214598504502) (lf 221207) (lf 221207)) (node (lf 68723570810909) (lf 8043735265026314502172) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 9127583752) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3211625) (lf 101166478721066) (lf 1122437)) (node (lf 1400875) (lf 6641530507245635469328) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 8043600165833586163756) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 13153894463) (lf 16175194347) (lf 16175194347))) (node (node (lf 94568470151300) (lf 107214463729688) (lf 1044936275599523896) (lf 94568470151300)) (node (lf 31339638579237) (lf 783712100156669976) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416773) (lf 8855364995867386429492) (lf 16443416773) (lf 16443416773)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 963864889196724268) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 7822176177757792567324) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733455517) (lf 119854821228608) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 990866690986704904) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 1135009371618508858) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 6715389554328785485864) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1098983321566609416) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 491556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 111063023042616) (lf 11208351879)) (node (lf 1417261) (lf 756683910288834576) (lf 1417261) (lf 1417261)) (node (lf 7583948817) (lf 94564442964012) (lf 7583948817) (lf 7583948817)) (node (lf 1153054011731837160) (lf 15838576735) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 13087211544) (lf 9003002001051137835064) (lf 1187857)) (node (lf 64325524299797) (lf 1134999473395925016) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650899) (lf 1080962874669400116) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 1044950569250971730) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 95668451147822) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487963) (lf 9297933718055750565916) (lf 33539064487963) (lf 33539064487963)) (node (lf 12987084341976450695200) (lf 981901273442500692) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 7748380189865518874644) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368227) (lf 981897981551394894) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 9297969753449839362088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404841) (lf 1044940126843371540) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 882806686598234148) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 107214597963811) (lf 120959433146436) (lf 11342520455)) (node (lf 131403384971431) (lf 819734301314039824) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 1080958476085887020) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 945860937456959544) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 9003002007648207601732) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 98964099989528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 8855401025763917086774) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 9002677715489687502856) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280084) (lf 107214464286772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 837755296893321244) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1135039055815180400) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 8560090972305744085012) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 117658683703382) (lf 127005338443943) (lf 127005338443943)) (node (lf 15637995657) (lf 1134999473396121640) (lf 15637995657) (lf 15637995657)) (node (lf 16040943819) (lf 111063492804644) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 1062970465587003428) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7453250308979743342630) (lf 90117)) (node (lf 127005875298439) (lf 119857706958938) (lf 127005875298439) (lf 127005875298439)) (node (lf 127556637982856) (lf 7896161319033439420456) (lf 127556637982856) (lf 127556637982856)) (node (lf 9224444023324234301610) (lf 120952655151140) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 774708755769425936) (lf 127556637229126) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 837748701971038224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 7822257252446690033710) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 107764957872188) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 89620667432988) (lf 8117513259410799607882) (lf 14161436819)) (node (lf 135802102669491) (lf 100063611633688) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1080963974181027894) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 74770817515528) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 100066497396790) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 837755300651417628) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 12818571324) (lf 1597603) (lf 1597603)) (node (lf 3457291) (lf 8117396136133673811988) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597579) (lf 3408225) (lf 891803990382575654) (lf 1597579)) (node (lf 57728185999369) (lf 756683904919994384) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241738821) (lf 810742495222071340) (lf 6241738821) (lf 6241738821)) (node (lf 9298240007368016167084) (lf 945860936517435434) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11611021451) (lf 1080953530431176720) (lf 828760191998033970) (lf 11611021451)) (node (lf 102816619585683) (lf 8855401004873196158992) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916741) (lf 8855274923874838855732) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 945863680263340100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 107213658980392) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 119853210615832) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 9298239979323086733370) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606910172) (lf 120955406614536) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319067) (lf 927848738104918074) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 8855401011470265925660) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 882780300131205128) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 8707854076080038838292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 120957688315946) (lf 13221666949)) (node (lf 96218878664843) (lf 702640713149677584) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532684431) (lf 7600896322462261133356) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 13557555274) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 10939269144) (lf 7748515317645549535288) (lf 5301985295)) (node (lf 64325524299827) (lf 85768349646872) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206549) (lf 954862085102796852) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 1062958370959122502) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1080958479508570156) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 6641602571436743295004) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 1135039055815114816) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 801722100888141844) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 116561319460928) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 8043555127638289121320) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 860285395295158292) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 14764703780) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 134152767569976) (lf 7305658333200028598407)) (node (lf 1351139264859291684) (lf 7822194185559232315408) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1513271053890732048) (lf 8855364991469339918380) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 140753663525096) (lf 882810542271004722) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10805715081) (lf 774708756574732316) (lf 990902974870536252) (lf 10805715081)) (node (lf 134702591025301) (lf 927836086473162776) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 927841584031465526) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 1062970471157170268) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 837768497676632116) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 810733699129049116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1080981565830070358) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 9932603412) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274414894044227608610) (lf 113262784872526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503909063) (lf 837761893963087912) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 105014769303588) (lf 16175145129) (lf 16175145129)) (node (lf 3375425) (lf 120952453562404) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1135026965952036954) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181393995) (lf 9298113868637915480104) (lf 7181393995) (lf 7181393995)) (node (lf 8389533805) (lf 129749620613156) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033517067) (lf 819744752043212816) (lf 120959835799626) (lf 5033517067)) (node (lf 32439284441139) (lf 79171280175120) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 927837188803641390) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 111057050353724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190542357) (lf 89620667629596) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 113254932676632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 102261024358458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 1098953083654012936) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832378013) (lf 963877534855512118) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 85768349941788) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 134153237332063) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 891794094777925652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3539297) (lf 9002893904764476096550) (lf 1089541)) (node (lf 128105521160329) (lf 954842291477086224) (lf 128105521160329) (lf 128105521160329)) (node (lf 892997) (lf 8043591158634331406380) (lf 892997) (lf 892997)) (node (lf 1135039063399366828) (lf 1098983323848310826) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11611119761) (lf 1134996725959720976) (lf 8117459203021131530290) (lf 11611119761)) (node (lf 6863008549520194945170) (lf 1080943082923098128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330785941) (lf 954862082686713908) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135041812513980628) (lf 1044942872669577284) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 819749701120606252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 138546787385368) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 113257751363648) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 8117369107938839773192) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 963877535123947578) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 1080949679992864796) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 945860934235734024) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 828753594659684388) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 101167015591986) (lf 2617319431)) (node (lf 102816082649227) (lf 6641584550441164013584) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 8855274919476792344620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 14093639762) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 117658683621400) (lf 9002893914660080746552) (lf 13892722831)) (node (lf 33538930286629) (lf 810740295393411096) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 9298122882434240004148) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 1044946171204460618) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428896601853558792) (lf 837765199141748782) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717040857256) (lf 7600833263271384809500) (lf 101717040857256) (lf 101717040857256)) (node (lf 794719) (lf 8855401038958056620110) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 891794094777729044) (lf 2056383) (lf 2056383))) (node (node (lf 6510092321) (lf 131952334995520) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 9297933724652820332584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 882810540257738772) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 828760191729549348) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 14764703804) (lf 22541666230281)) (node (lf 1433647) (lf 810727102059282448) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 8855392013067104190508) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 990896933328093234) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 878300893853155356) (lf 1044956066809086012) (lf 3422724115)) (node (lf 1098979476296319124) (lf 810743593928343576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1753300) (lf 1080963973643763766) (lf 1753300) (lf 1753300)) (node (lf 16846315739) (lf 1062977062656868447) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 954870335466537012) (lf 14698373275) (lf 14698373275)) (node (lf 855786745484361882) (lf 8855247889082935050268) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 1080983764853325914) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 115458653700116) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368103) (lf 116559172075604) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 837761897721184296) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 105015306240036) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 990899676335603748) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 127554489745446) (lf 1335429)) (node (lf 22542605918217) (lf 13087211616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 1080956277062631464) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 12819185706) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1400971) (lf 927831143100301328) (lf 129756465823826) (lf 1400971)) (node (lf 92487031301390908245950482) (lf 7822347307946563190800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 6863008549512073887796) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 127550328922172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840614172431630340) (lf 774711505823563816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8053587992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 927843785873408058) (lf 6510321755) (lf 6510321755)) (node (lf 139105067180253) (lf 8560036922513145774088) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 107214598307894) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 927827291588378652) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 74773166325768) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 1098959680723976212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 9002920926362240368678) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1134986279256260624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302214727) (lf 9297969755648862617644) (lf 5302214727) (lf 5302214727)) (node (lf 7584210991) (lf 1564732) (lf 7584210991) (lf 7584210991))) (node (node (lf 94567664795780) (lf 94568939094040) (lf 882806686598266936) (lf 94567664795780)) (node (lf 8929061901273685835922) (lf 9298239956233342550032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804037) (lf 1135006070465888308) (lf 14832804037) (lf 14832804037)) (node (lf 9298262528114529304756) (lf 909835989198389318) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677910035) (lf 927836092177694764) (lf 1677910035) (lf 1677910035)) (node (lf 35737953542185) (lf 6862945485923151052828) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556701) (lf 117654187327552) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 8560117987306438590472) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 1080966176089964602) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 9298239962830412316700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1044909887320743944) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 11408850980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 12348522552) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 7822176171160722800656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 647185) (lf 954857684640202796) (lf 647185) (lf 647185)) (node (lf 13577380161132323242088) (lf 15570821224) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 13087014936) (lf 8707809059874974351416) (lf 13892706439)) (node (lf 64325255864341) (lf 92365419511832) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 1080962874132398132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 990907379560972370) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 3959660571) (lf 3959660571)) (node (lf 12416614568) (lf 774704904257503260) (lf 12416614568) (lf 12416614568)) (node (lf 1827035) (lf 1135020364117311566) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 1098959680723779604) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 138549404860480) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 7896017203845363302440) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 909832138022010900) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506487) (lf 1044932977064558628) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061028098951421956) (lf 3506559) (lf 108864805060676) (lf 9740061028098951421956)) (node (lf 11142328850567594852366) (lf 8855247882485865283600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953392339) (lf 981879283209945132) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 105015708975160) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 8117513256112264724548) (lf 10134659219)) (node (lf 31339772796967) (lf 927840484519739416) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 927841586850152502) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 81372987424776) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477269) (lf 107214464090164) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 7896026204447548293148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 131949449314400) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 134150351650836) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 116561319755860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995717) (lf 92365419708456) (lf 15637995717) (lf 15637995717)) (node (lf 16846266603) (lf 107758515421220) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 990900775847247908) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 828753594928267302) (lf 1335431)) (node (lf 57727112241161) (lf 131954482544752) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 9298239969427482083368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823917) (lf 105014769451050) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 134155183489116) (lf 11476885643)) (node (lf 133602945179827) (lf 954842292282884112) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995510293) (lf 837768491032854580) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676543674628493180980) (lf 891820484734795844) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283283) (lf 981877088682983464) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 116554675683352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 963872581281824826) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 9127297032) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778267) (lf 1135007172595253302) (lf 778267) (lf 778267)) (node (lf 68723570745373) (lf 954848889352650780) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 860285394489851912) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 9002902902068126203924) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 11408998442) (lf 10000343173)) (node (lf 32438747504683) (lf 6715317483540607893520) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 819749696624312364) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 13154902084) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 100066497314840) (lf 1062950674377441336) (lf 1171471)) (node (lf 31339638579221) (lf 819740897712504856) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295802005) (lf 927840487338524724) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 990900782491205702) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 981879287706239020) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 8043537106642709839900) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 131948912312384) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 1044909887320457224) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 1135014320964337722) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 6862963506918730334248) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 105013292859412) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 13153894436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 115461069619256) (lf 13355835527)) (node (lf 33538124898341) (lf 9297915697060171284496) (lf 33538124898341) (lf 33538124898341)) (node (lf 925793) (lf 1080958476085624876) (lf 925793) (lf 925793)) (node (lf 1153054011731837160) (lf 16376127604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973577) (lf 138549404860440) (lf 909834881834975292) (lf 1140973577)) (node (lf 64324987297813) (lf 810742494416699416) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 1135006070466347060) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 1062964973599031378) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 107214061436974) (lf 10537361555) (lf 10537361555)) (node (lf 33539064422427) (lf 6641611578635998052380) (lf 33539064422427) (lf 33539064422427)) (node (lf 843877) (lf 1080980466318442580) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 1400995) (lf 113260637192270) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 6863008542915004121128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 1044916484390510612) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 945857082320945188) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92918464454789) (lf 89619861536784) (lf 127556503011396) (lf 92918464454789)) (node (lf 131403384971407) (lf 819734303461523472) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 94566053838892) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 990896933730746424) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 8707908145663846449220) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 100059853537304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 981884780768084022) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 747672307484622856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958042) (lf 1135006073083625524) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311931) (lf 7600896313666168111132) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 12818571300) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 9002812830075578630164) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 117660831187030) (lf 100616656707719) (lf 100616656707719)) (node (lf 1908933) (lf 7822347321140702724136) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 111057050353700) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 1062977062656868388) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 97867675353126) (lf 155653)) (node (lf 6715398561535624495238) (lf 119859854442586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 954855486422417448) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 127556167467044) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 783715955024183312) (lf 129755660517446) (lf 1138699)) (node (lf 1071961176664227982) (lf 9297996761853464100880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 954858784151830574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 107758515421244) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 107212853477404) (lf 9003002010946742485066) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 102258876825624) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 927843783054721082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 882780298319003656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832345243) (lf 107214598045750) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860077) (lf 9297996768450533867548) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 108864469721158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8560117993903508357140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3440993) (lf 990883183661121574) (lf 1335443)) (node (lf 101716168335497) (lf 810727101253746704) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315480645) (lf 7600869300864496861228) (lf 7315480645) (lf 7315480645)) (node (lf 1080994218402152620) (lf 945849386612178986) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11611119755) (lf 1080971122617221136) (lf 9002839868166017318962) (lf 11611119755)) (node (lf 133603213631667) (lf 9298122862643030704144) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416787) (lf 837768494790950964) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461493) (lf 990899682979577924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 1134999476013858856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1135026961187029016) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 1135009369001230394) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 127552476479496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319063) (lf 954865386523361338) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 981870487116922908) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 891817738707189768) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 9003001981259928535060) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3457393) (lf 127554758180906) (lf 1105927)) (node (lf 129204361732267) (lf 702640714760290320) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071978770998051014) (lf 7822257251347178405932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 13556768842) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 13086752792) (lf 8117450199120411656248) (lf 9731956875)) (node (lf 29140480991253) (lf 1080949679992307736) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9298113875234985246772) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1098987173548294214) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1080971124496269356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279021593) (lf 6715389547731715719196) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 954876377143345230) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 828743699055018004) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 119857706909760) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 774711501327269928) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 81368088805396) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 15570108452) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3416479) (lf 13153894460) (lf 1122313)) (node (lf 1351139265865949226) (lf 774698307187736592) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1728595) (lf 927836089292013612) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 882803389875388466) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 783715955829489692) (lf 1062960569982206012) (lf 87970662170760)) (node (lf 101167217918100) (lf 94564442800152) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116066455) (lf 954863182198341686) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 1062970465587028060) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 98966985769012) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 7822230220953321111580) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 117655798022230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 107762072190996) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274378863047984037892) (lf 1135020368882270286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036103) (lf 7600896320263237877800) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461608) (lf 516132) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408193) (lf 127550328635428) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 108862791794726) (lf 1106053)) (node (lf 8486322024707295297670) (lf 131952334995552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181262859) (lf 963862685677174824) (lf 7181262859) (lf 7181262859)) (node (lf 7584194605) (lf 134153237332004) (lf 7584194605) (lf 7584194605))) (node (node (lf 9814001136677396004875) (lf 837759150552727568) (lf 127556905664586) (lf 9814001136677396004875)) (node (lf 63225878470707) (lf 1080943082922835984) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 954858784957300782) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 115455096930364) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46732801155093) (lf 107212853674012) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 116553870213144) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1080966172667019322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 91268592222216) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832345237) (lf 981884785264377910) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311925) (lf 1080949679992602652) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 860268901815189512) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 909808493555843092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 7748542329347709157414) (lf 1409359877)) (node (lf 101166412513416) (lf 79171279847440) (lf 101166412513416) (lf 101166412513416)) (node (lf 893021) (lf 810742497369554988) (lf 893021) (lf 893021)) (node (lf 1957999) (lf 12819251250) (lf 1957999) (lf 1957999))) (node (node (lf 11611119749) (lf 89620666875928) (lf 9002902918560800620594) (lf 11611119749)) (node (lf 8929061901273753084066) (lf 79172891050000) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134704470319301) (lf 98962489475124) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980596) (lf 1062957277017636932) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957683957892) (lf 837764099630121004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772715033) (lf 131949449314328) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057693) (lf 1135020364117164096) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 9002812823478508863496) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 981891933633462330) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 85769960816668) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 945830694914506760) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 91263491948580) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 11945869362) (lf 4764803079)) (node (lf 129205167022219) (lf 6862945479326081286160) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 837764096744439852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 14765514844) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 117660831105048) (lf 8117477220718175928376) (lf 11745222795)) (node (lf 64325524332597) (lf 819747494782369816) (lf 64325524332597) (lf 64325524332597)) (node (lf 47834326425623) (lf 981883681256456244) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122665) (lf 1062960575552520266) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598984) (lf 95668450885678) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416630964) (lf 7822194192156302082076) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 981897974907617358) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 909808493555646484) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 131954482479168) (lf 10805813393) (lf 10805813393)) (node (lf 15369674949) (lf 6715425583125804515368) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642281) (lf 882786897200971796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 97860561813540) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 15570108476) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 7600869285471334072336) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 9298113870836938735660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 1044940128856637490) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 1062970465587003452) (lf 5570207763)) (node (lf 134152566751380) (lf 95663954444312) (lf 134152566751380) (lf 134152566751380)) (node (lf 67626206978131) (lf 100063611715638) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 1099005865245966440) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 981883685752750132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078634) (lf 810733702887145500) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 119854821277786) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 120956211920916) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724216359) (lf 116561319559252) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173319) (lf 9297996775047603634216) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255266859) (lf 105015708942372) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 1044942872669356068) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 129753513033766) (lf 1597573)) (node (lf 57727112241189) (lf 138549404860512) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 92367030583336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057873069) (lf 11409285162) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1663115) (lf 927848735286345744) (lf 134154512400466) (lf 1663115)) (node (lf 92487031319405306755432466) (lf 927820694518611984) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 819754092523339828) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 129749620613180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371454885892) (lf 878304193193394216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 113256140750872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 954865382027067450) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 93467615510536) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 1080963977066709046) (lf 270351) (lf 270351)) (node (lf 33538661785629) (lf 8855364982673246896156) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693605) (lf 860280996443275272) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 7748515297854340235284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 9002956955159259398182) (lf 4630683653)) (node (lf 1044936279962468488) (lf 6198808649475800924176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449731143) (lf 819749694476828716) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 778300) (lf 7449960495) (lf 7449960495))) (node (node (lf 94568470151306) (lf 107213926793240) (lf 909828284765143096) (lf 94568470151306)) (node (lf 1482805) (lf 1134986279257047056) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 7822347327737772490804) (lf 16443482325) (lf 16443482325)) (node (lf 1135041811574325428) (lf 909835982755938374) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3691192343) (lf 927848737165393964) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 756690503600504860) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369885) (lf 1080981565829988416) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 909801896486076424) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 102265521111098) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 1134992876326813724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1062954524547579912) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 11945787428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 107764488110136) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 756683908678221840) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096335) (lf 963864884029161516) (lf 7584096335) (lf 7584096335)) (node (lf 132507192107241) (lf 15570108511) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 131952334995480) (lf 9002956965054864048184) (lf 13892968591)) (node (lf 33538661720085) (lf 1080956277062172696) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 98964100350004) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 990907373118521426) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 981880387217866798) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 8855211860285916020764) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1080977168320561230) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 91269397528596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 954876383787122766) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 810740298346299432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 945837291984273428) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522871) (lf 1098976173398310948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 111063828348996) (lf 92918464454791)) (node (lf 11142328850567594819598) (lf 810727105817378832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361361107) (lf 8855419034664868462636) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 882810542673657912) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 89620667170844) (lf 9002956971651933814852) (lf 10403094675)) (node (lf 30239992635415) (lf 98962489376792) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 9298086854736732602422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 6567707497755597504520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 1080962877555081268) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 819740900531290140) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 1135039055815114848) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 801722101559345172) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 1135023667417153620) (lf 100617059377319) (lf 100617059377319)) (node (lf 1908935) (lf 1080956277062369320) (lf 1908935) (lf 1908935)) (node (lf 15906726091) (lf 108864469516324) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 1098987168514752548) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 7231952430489609371686) (lf 1597575)) (node (lf 31338833158153) (lf 138549404860536) (lf 31338833158153) (lf 31338833158153)) (node (lf 614469) (lf 1134999473396580392) (lf 614469) (lf 614469)) (node (lf 139104396091565) (lf 882810541734133802) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624369291) (lf 981891930814890000) (lf 129757942218856) (lf 13624369291)) (node (lf 102816485367955) (lf 8855391997673941401616) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045589) (lf 7822257255745224917044) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 909834889686761540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626117) (lf 92369916264488) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1080980466318344216) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1080966172667281466) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 107761266884616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 516119) (lf 1135014320695902262) (lf 516119) (lf 516119)) (node (lf 95509714816837451367415836) (lf 8855392004271011168284) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906709733) (lf 860288693024784392) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 8117477200926966628372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 107763548586026) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 6862891436130552741904) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717255) (lf 819749698234925100) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 13154115652) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 107214597963800) (lf 1098979471933276216) (lf 3154255887)) (node (lf 64325255864371) (lf 85766202163224) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443416725) (lf 8043735278220454035508) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 756690505747988508) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053717661) (lf 8053850176) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105591) (lf 1098953083654209544) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 113260637044800) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 774711499179786280) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 81370236092436) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 13288128548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 120958627840056) (lf 11208417415)) (node (lf 59926403964965) (lf 6641602564839673528336) (lf 59926403964965) (lf 59926403964965)) (node (lf 794641) (lf 94566053576748) (lf 794641) (lf 794641)) (node (lf 132507124990184) (lf 16375513183) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2214731785) (lf 138551552344088) (lf 990899676335603772) (lf 2214731785)) (node (lf 101716973740181) (lf 819749693805658136) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 7600896327959819272246) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 1062964968028889170) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 783712103512260636) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 116556286394452) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 93468420816916) (lf 8658067553) (lf 8658067553))) (node (node (lf 1466531) (lf 113262784675918) (lf 1466531) (lf 1466531)) (node (lf 14430101703) (lf 819747495453573160) (lf 14430101703) (lf 14430101703)) (node (lf 16175145189) (lf 1062954525352886292) (lf 16175145189) (lf 16175145189)) (node (lf 3178813) (lf 1044936275599491108) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9731907717) (lf 107212047581200) (lf 129755526299716) (lf 9731907717)) (node (lf 131403384938639) (lf 819734305072136208) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 1135001672419639340) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 1044940129259290680) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 9003056050843736145988) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 927841584031383576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1080963973644025910) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 9127100424) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020038606868) (lf 1135014320561684532) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064504365) (lf 7822257242551085383708) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 105014769737770) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 828743699323617300) (lf 3260681) (lf 3260681))) (node (node (lf 127005875314855) (lf 1080981571400237142) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613961) (lf 927833888658145320) (lf 1613961) (lf 1613961)) (node (lf 16846250187) (lf 115461539381284) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 1099005860212703268) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 101166210285606) (lf 286725)) (node (lf 8486322024707362447522) (lf 119859854639194) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6107553867) (lf 8855392010868080934952) (lf 6107553867) (lf 6107553867)) (node (lf 7584194667) (lf 127550328922148) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033287691) (lf 810737552788455440) (lf 134153707094086) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 927820693310537744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 1135002771931004974) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 108864469516348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 9003002015344788996178) (lf 1220629)) (node (lf 135802102669479) (lf 102261024309272) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 954865381221597242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 990866690986508296) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813397) (lf 927848737836482614) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860061) (lf 927827290380304412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 120959097626716) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 8707691946493453205524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1044926379994873894) (lf 1597587)) (node (lf 128105521160359) (lf 819734300642705424) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315628107) (lf 7822230229749414133804) (lf 7315628107) (lf 7315628107)) (node (lf 1135039063399415980) (lf 990896932791222314) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10537279621) (lf 89619862323216) (lf 1098976173398392882) (lf 10537279621)) (node (lf 133602945163411) (lf 981863890047156240) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 9297996781644673400884) (lf 14295916693) (lf 14295916693)) (node (lf 139104664330421) (lf 990899676537126980) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954848892909928580) (lf 783720904101576748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558569) (lf 131948912312344) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 113256140750912) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204256988) (lf 129751499767816) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319055) (lf 954870335869190202) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 8855419025868775440412) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 891787499385962504) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9003056024455457079316) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 129753781469226) (lf 1006706695)) (node (lf 102815948431499) (lf 9297861653864642740240) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 8043618180232095678508) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 14966931530) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 113262784528408) (lf 8560172056890246201400) (lf 9731956871)) (node (lf 64324987412517) (lf 1134992876326060056) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 8855401024664405458996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 990902975072010314) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 94568939716652) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 6862963500321660567580) (lf 101717107974313) (lf 101717107974313)) (node (lf 138553297895580) (lf 8855392031758801862734) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056431) (lf 81367887282196) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 10939531328) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 8855211866882985787432) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 105013293056020) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 15838576676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 13288128572) (lf 13745036271623)) (node (lf 15906218155) (lf 8855211853688846254096) (lf 15906218155) (lf 15906218155)) (node (lf 50033618231379) (lf 9298086849239174463532) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 891817741525762098) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1098989367538040892) (lf 1204243)) (node (lf 134152768102578) (lf 94566053412888) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 963870381587300406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 1098999268176199772) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 107214463828020) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 8043591149838238384156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1135024762163822678) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 108861583835156) (lf 8657969249) (lf 8657969249))) (node (node (lf 88255274414891845003001860) (lf 963886881576763476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777927) (lf 7822257249148155150376) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 1564708) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 129749620326436) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 111061815083046) (lf 1138821)) (node (lf 1384489) (lf 131954482479200) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 981877084186689576) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389500973) (lf 12819152934) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171595) (lf 89619861864464) (lf 129755928952906) (lf 1171595)) (node (lf 92484965266054652776169490) (lf 79172890787856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045651) (lf 8855392014166615818286) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867109) (lf 120952655151164) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 6442975256) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 102262634971194) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 6789149491433807593480) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489084564) (lf 981891933365026870) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221912093) (lf 85769960554524) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258149) (lf 666607518017028104) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 945837291111677972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 8117477210822571278374) (lf 2483101701)) (node (lf 127555698237606) (lf 1080943082922508304) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315628101) (lf 8855247897879028072492) (lf 7315628101) (lf 7315628101)) (node (lf 7584211051) (lf 11946156082) (lf 7584211051) (lf 7584211051))) (node (node (lf 774704907479498884) (lf 107212852920344) (lf 8707854092572713254962) (lf 774704907479498884)) (node (lf 8929043885775664726162) (lf 1134986279256850448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 1080962874132135988) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513849524) (lf 1062957271447494724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087519248516) (lf 94568939257900) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136297) (lf 6346436651858344083484) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 116554675683392) (lf 8389369941) (lf 8389369941)) (node (lf 1056863) (lf 828737102253850632) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 102265520914490) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 1134992876326617116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 990896930509520904) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 909818389160312868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 120958225186866) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 756683906530738192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 794703) (lf 9297996777246626889772) (lf 794703) (lf 794703)) (node (lf 7584211049) (lf 14764728412) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892706443) (lf 119859854393368) (lf 8707773031077955321912) (lf 13892706443)) (node (lf 31339638464533) (lf 92363272028184) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 981883682867068980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306077753) (lf 1062960569982378058) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345582600) (lf 927837191689322542) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717040857256) (lf 7895981168451274506268) (lf 101717040857256) (lf 101717040857256)) (node (lf 778327) (lf 1080977167783559246) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 990873288056274964) (lf 2023615) (lf 2023615))) (node (node (lf 10805805200) (lf 10939727936) (lf 10805805200) (lf 10805805200)) (node (lf 14295801989) (lf 6862999535715749363752) (lf 14295801989) (lf 14295801989)) (node (lf 13282160193960349040680) (lf 891817739512496148) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359031) (lf 891810587452260388) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 15838576700) (lf 9740061028098481635332)) (node (lf 61026049810471) (lf 7822230214356251344912) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 963864884700430380) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 1062954527366152242) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422740499) (lf 878301993364799516) (lf 1098999263142838332) (lf 3422740499)) (node (lf 134152768102548) (lf 819754091852234776) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398278171) (lf 927841585239539766) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 1099008064269221996) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 981891933230809140) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 9297969746852769595420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 1135026961187078234) (lf 1876131) (lf 1876131)) (node (lf 17249042672) (lf 127553281785876) (lf 17249042672) (lf 17249042672))) (node (node (lf 30239724199943) (lf 1080980469741125716) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 927833887450071080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 12818284580) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 1062957271447273508) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 134151559610406) (lf 1138823)) (node (lf 31338833174537) (lf 138551552344160) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 1134999473396383784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104127639725) (lf 860285396771553322) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 954870333050617872) (lf 127558113624156) (lf 11476787339)) (node (lf 102816619602099) (lf 8855364976076177129488) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 819754096281436212) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 134153237332028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 92369916002344) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1080977167783411736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 954865383637680186) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 765686707470549000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 100066497855542) (lf 778273) (lf 778273)) (node (lf 68723570810925) (lf 9298086840443081441308) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 12818907144) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8117450179329202356244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 97867943788586) (lf 4630814725)) (node (lf 127555698237576) (lf 6346382602065745772560) (lf 127555698237576) (lf 127555698237576)) (node (lf 5302181903) (lf 7600878308063751618604) (lf 5302181903) (lf 5302181903)) (node (lf 7449731119) (lf 1826876) (lf 7449731119) (lf 7449731119))) (node (node (lf 94568470102148) (lf 107214061027352) (lf 990893079265771576) (lf 94568470102148)) (node (lf 33538930286643) (lf 774704900767711256) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832803989) (lf 927840485727911988) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 945864786217418822) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 954870334929666092) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 7600815248872875294748) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766869) (lf 119853210615872) (lf 139103053766869) (lf 139103053766869)) (node (lf 974911) (lf 945830694041911304) (lf 974911) (lf 974911))) (node (node (lf 8191210140627507527822) (lf 107214866939962) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1597507) (lf 6641602578033813061672) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1062924286098661384) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 12348489764) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 108863999754296) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 8855193839290336739344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510206993) (lf 981879282807078956) (lf 6510206993) (lf 6510206993)) (node (lf 141303419347177) (lf 15839256684) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 10939727896) (lf 8707854095871248138296) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 92367030124568) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134471) (lf 1135006070466150452) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 1044950575089516626) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959644171) (lf 981891932828155950) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487979) (lf 774704905868115996) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 963886874932985940) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 7231871355800711905300) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 963883583041880142) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 8855247895680004816936) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 990896931314827284) (lf 16175145191) (lf 16175145191)) (node (lf 3359035) (lf 101159096746020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9731907719) (lf 107212852977692) (lf 115461874925636) (lf 9731907719)) (node (lf 96218744414351) (lf 9297969740255699828752) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 9298140892434703007788) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 891817741928415288) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 8707854102468317904964) (lf 12013707411)) (node (lf 65424633258023) (lf 1080962874132037656) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 954863183003811894) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7231790284410349322248) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 98966986227764) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738222026797) (lf 8855256896282189807644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 138546787582048) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391))) (node (node (lf 96218610196615) (lf 981902379597906006) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630345) (lf 92367030321192) (lf 1630345) (lf 1630345)) (node (lf 15906726059) (lf 108858027065380) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 1098989367538040868) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 8560118003799113007142) (lf 1204363)) (node (lf 57728185999397) (lf 138551552344184) (lf 57728185999397) (lf 57728185999397)) (node (lf 761931) (lf 783720899605282860) (lf 761931) (lf 761931)) (node (lf 139104127590573) (lf 891817740988891178) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 89619862126608) (lf 134155988795496) (lf 13624500363)) (node (lf 133603213615283) (lf 954842293893496848) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 7896044232040197341236) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 909834883244310596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670533) (lf 107213658783784) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 117654187327512) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 102262635233338) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975724) (lf 111059801817096) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778263) (lf 102265520652346) (lf 778263) (lf 778263)) (node (lf 1564735) (lf 9298113862040845713436) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 105012487749640) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 8117513229723985657876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3244397) (lf 108863060230186) (lf 1220741)) (node (lf 90068884532266470469812234) (lf 702640711002193936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 9297978762848117375020) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 14966882372) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 102265520603160) (lf 7305793459875714990136) (lf 5301739535)) (node (lf 33538661834789) (lf 963856087935844376) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206597) (lf 954862083492184116) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1044943972181205062) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 94568939520044) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 8855193845887406506012) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944788) (lf 138546787385408) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105583) (lf 9003001974662858768392) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 113262784528448) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 7600833269868454576168) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 860280997248581652) (lf 16040911047) (lf 16040911047)) (node (lf 3260715) (lf 13556596772) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 127555697705016) (lf 13355901063)) (node (lf 59927477723179) (lf 774698305040252944) (lf 59927477723179) (lf 59927477723179)) (node (lf 925713) (lf 1135001672419377196) (lf 925713) (lf 925713)) (node (lf 140753663541484) (lf 860288695843356722) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1224996691971784712) (lf 756694358065217564) (lf 1062957271447273532) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 837764092583575576) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430036119) (lf 7822257256844736544822) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 1098993770618060882) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 107214061633582) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 6715425576528734748700) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 1135023662652194900) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 97866467393556) (lf 8658067521) (lf 8658067521))) (node (node (lf 29140078370853) (lf 1080977171206242382) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 819747497601056808) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 1062930883168428052) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277117) (lf 1098979471933243428) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11342520453) (lf 878287698908119056) (lf 134153572876356) (lf 11342520453)) (node (lf 855780147877691534) (lf 837748699823554576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 9298239971626505338924) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1062954527768805432) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 981874339434151964) (lf 9003074065242245660740) (lf 12013756563)) (node (lf 101717107957927) (lf 100062001020952) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 100063611977782) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 801715503818375176) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020239958036) (lf 837769597188259894) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33539064504349) (lf 837755299040804892) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 1564767) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7231952420594004721684) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 117660831383638) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637979273) (lf 8855364989270316662824) (lf 15637979273) (lf 15637979273)) (node (lf 16846250155) (lf 115455096930340) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 1099008059235991588) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p34581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21643c944fb89f606da8fac035079547ce7ec8fdb006a03b408a91a1079547c625e86aea3df15cc35651ed8fa6205641488148fa321643e84f5b80b206da7abcf571eb547ae25b8128909f1e3442751e980b2477410451e78b4a0f428f2c6130c3216128f1c169025d09f63aa827d036d478603085c707dd477e0ee86e90dc60aca8eec0d1019a00a21e5c3b9079500762ba801d0411476e2a5876b0ab13f2e0b38fcaa0530de48ed4f598dce14ec3904485878a12127abcf571eb2127c8144f57892e124c7ab51db8a4e47228ecc3ad019244da8ebc1bd06f2054c0bc50f3892e43ca408c7630a9e475c2338817103221bc4328821102215640c984d28f3f1fbc3cf51c9839647228ebc1590dc2119c27a51d58dd20db28e9c63b0c721612368c54b0ec6156436891d1904a215e42c885695f7152c0df85270ab1245648a8afb159e0cac5664afb86860cc45ee4915868a0cbc1a08afa916324544588343123124561a28341118923864708919123e474448a4be7837a2f9c60291d186f2472281ac5bd0bc931363e487f097c33e9487c8495220d1216342848496072f845814b8f989a2e3c5c1837716ad40ae3b6861d0e3d3d6e7ad9035092a40aa84ad07f1ee6125484a448582061212491c92311b201ac45451cf8a62148c5d651cd8eda45bc8de8584a397248c4e8833f11b147262a5876b0ab245e41d951b9878618042c24c4da37231741bc8c4c99db15d400e820a86df0ea41b74be199da0cfc1948be099db2fdc1968cec96072c0c56b83271625471e07c8486a38b46f48df51c38032020a8e0c16706e146fe02a820aa37b17142e08754a37709041b6429383ae0a4a8dcc383071e343a8dbc6e906dd45be3b6916ea36b0f1424251b390761dfe40f877ea36307642de820686e30ea41b851af87521ba41b851ad8c02027c12a51ab8eb21a4c3834285875a0a128d4c58d0ba1325e1408c578c8e190c2c24af98b1a0f2a577cc5715de2be464a8343192d2be6194833119612bbe62b8af915de0cac57851a7875219dc33d836ca34b0754045823e8fef207c3fb478d903e1e328d1c4b50d5d46863fc878f8fc21e3a890c5c72241467e3af83b08e4f02ac052872700b200a28acc591005e45623e4c85f0f914676306860b18f943fe8ce85990b2a43fa8cecfef0b223fc28cdcfbb0426402a3f9c10309110bee1d282fa8ef71dec3f95177874245da8ccc3c100b603541f7519785fe44828cac029224e0a9c18b5193812a10528c8c16102ba10528c7c5550c5600a40ad81b68f8f21bc3e3518d90461e664328798a3171b943718584817317e432540b5816a003c05c420983b208228c4c095082d44860ec9120a30f167c2f251858dce14ec391518382aa13da224c55701aa11228c0c095083145fe37584750a1145f629d8724a2f716742fa8624a2f31fac413c829104d45de0e583b4a2eb00fc88d8028a2e71b840ac8360a2e30ea4378916f8c721d528b6c55307521bcc3aa516b8d0a040c15751698cea1ac28b3c2c9093e03ac08a51658b1e079a8b1c5b5009e0f6a8b0c21322bf07948aec06d10c31eb43bdc8610ef5456e31f865ea2b3074416b826103d1455e0e887ab0fe220dc0f383cb0d2a17428aac6e90ea9454e3b6871ca2a308840f2514f83a20b5c12d81e890a702bc0c08187036d20fe429883e8eef1ddc426869aa29b1b1c0a18316a29715fc2b583d0a293195c32a8754a28f125c0768114a28b06fc0d085590f4221bc4105143822a45063d8878b90821e2a89fc1370d72053436b913d8f2a20a442d513b897a04a289cc63d0cbd44de31f8284a26b0e9409a86bb05fa1b5c3e7886f10a904be3738508825304bc0088128a2670f0c89946638b7a089c182805d0415197632e873f0cc544ce300809f082d44c6378836ca25f161432586770ea944b62b085cea23703d407981b6889319242244283875a0a0a887c5570c921132393c181030e02940db80f3221d1c96392873b0e4d443e0ec80b1005206040c3910e90030774170911a8ffb155c22447fb903e20023b9c7730ff5001e003800505861ff2895c7fb10be20da262c3bf09891eee42f87baa253109c83c480b8eee202a41cc5b107b11dd63ba88388ffb0d5c33482948f9b1ddc3e647cb8eea1ff2262c5a7098a0f4213fc3ad04fd1ede42f87b68f7b1f2c42987bc8f0b211c3c2462b827a050401446278c5615a43135127827e04ec01451258dce058428451238cbe1674330512180c2082a1d9c3a10765447e16e80f7055d1ad603a807b00511abe35a856b0d5d34266848337063e0ccc5f04d099a1233b41908bf69a130c9419d8bdc98af315c684833d064a2bea684cc5719da0c8c5894c57866e0c7c19a8b02988f315c1c48375188e31242888c4498af447c684837d18ae144462c4d099a161444684511f98a644761be8d06a23703dc33d82aea23305740b08418859b0bfc1a641e583a2079215ec2cd1fbe0af47f482b9214d3f2e3a1873b048e0dc2166cfcb059a0adc1658fd4a22f445c16682cb1f9142f63a1873b02be0dba15ec2bd05a23f32852cfb9058e41327efd0bd1f973f7c16182d71f953f7e7ef82bf2149445e7db82d720c542f67eb90a3058e42f288ad06f0ca241b2889c335066e2362888c059221f01740db510d80820f4212fc25f04c23eca885c1cb0761) (ReplayFast.packedGroup 6 0x4a3c66d852b08b63364835876d071e0de46188ca50c3a4a12947ccb125624a3c5b652b1a5623352959c1ad01c94ac695992bb19b21db46588b6d089e32ec31e92bd0a1e4ac295ec38f255e30c295dc45b19a94ae63c992b78fce0ed2959c50f2566336a95ac6010ff94ace5b68cb107263354958d1c919614abe30e865ea55b29d4955c45d19a94aa607b812aa54f187491e52a58ad215e43585299848e4a62951c3e108954a860858176a53f0ecc0bd929d8f3a1faa931d2630795456e3b6861d22b54a6e0ff9299854600a294bc241235d463e053918ea4e308e40a99270a52b01940a6415d82b6057401452938c0a09a2948c163036d49c61c39270a51f14b41c9906a8f0b1e143d1528d82be46ba945c15b0232063a944c73d0e8a1c8a943c5e30cb54a163748722a50708ec81d52818d7e1d5293fc6ed06de19fe33f8754a4fb174493dc7750f5949e62ff8256a4ef1bc41b8527587261d7c1d9524384821cec39f8371035a490a939c74706e149c636f8362a4df17dc12852678c7e0324330926701c949b63af926b87661c24934c8410fc9499e1149136a4cb07d418c81b3226d498e3da87f8a4c31b8420384f6a4bf0ec492ed2150299496e8938318a4b31bcc28652578c7e49562f18660a4a7020491d52518c361612927c0a9014600a2926c50d0a1611cc2a3524b8d7a04e426a5249807e02c2923c0c701c94916064924384820a0a920c709247f1e7c43551958bc6465291ec5e30cb948ee06580e4a47305643708362a46f056427b523580aa0822919c0cb089619841fcc3f901c948c62de8208a45f0584285522d8dba13da915c3f701c948a60b586f30a15489e1ee8446a44b06f4911c769076548860648282a43f1dac1d9521da31a05ea90dc0c9242148660a9817aa42f025405b48498fda212290ac7950fd5484e0648241242318fc141520f8c920a0a13ac63704e9483640587f489eb1b7427a520b9026134a904c8411045481e10d8fc4a40b1fac41391daa4071fdc3d25201905e20828ffc05100a606da8f4c59d0bc947360d08830a39718f422551c5802e020a8ddc59d2069467e31e8658908f1b7442351958c7a19828c1cfbb0b2e3f228b7c52d23f9459e2498f64a2cb1f6c3ae852d104e47f28b0c0cd04fd455e31f8280a29f040c34282b0a28b3c9c2c98f1ca26b2104386510b83b24732393c03f0e4d325e2cb915684fb0eb413e4853807e214a581c3ab23292be62a5914490231ae440848b1875a325a43ac1d9238921ce017916090e307648f445598ec61562437c331226921b60188af890cb1b948b748639162472a42fc3ad2375216648a8b02909b0e848cf48478a9a460a41cc3bb107120a62cc914e903f07448b2481b806a459a147c1d7051d07860e881e0876b0e841da4273874e09ca11ec1d5047908fe0ea823e87ab0eec1ea43db87760f6a17ec3a505f907ce0e981f284eb0e9c13a42f9874a0be20f3c1d103cd078e0e881e283d307440f4429583ae0a52148c1d705211fbe1d0910a87630e841d843af87420eba236c3bd08d90f5e1dd83d687b30eec1ec446b877a11aa238c3bd08e113de2a684f689e7153427947a18fde1e823f6c7ef0fd91f563f787d4834320a40d0479d90521e723f0c82910351e1e41487868f2b20a43ca47b58fc21ed23c0c7e10f01201640f8804811b211c0464845908e21123e1c8470f85204e42c881290832194431481990ca20623ecc8650fb120be437882e8ee321bc3b8481790de205a407c86f101d1f5e43787d68f9f21bc3e74835908221323efc8410fbd1ea642f87a88017217c005480790be201a39cc8750e7120ce4388738906321cc39c482f90da1ce22b2c8310ac920b641785648f5320b42b247a7906a15923d2c8330ac906863d381a08f471e940d047a18f5206823c1c7a303411dc63d081a0811b1e0c046400b8ee2002a260c04309820f421b0c3a306c10d8e1d1836289eb153427a44cf8a9e133a269c54f09a513462a784d089ab153c26a446f877a11ba8fec54b0ab1479e1df91e6a3c7154c8f151db8396476a8eac3a923a904be2a9812ea37f07648df510d877e44328dcc1db237146de1d491b6a38f0f148e351978b8e465a8bbc76b22ed46962f791a4a3230f0c8c851938786464a3f9c6850fe546061e19180a2e70e8c8b95189878646228b1c3bb22c5452e020914aa2ff154c8bf5137875a44da898c3a92261449629d912485030eb41404287875a0a1a226c5570899093e0ed824e84a7076c129425183b609428f0c3c3221914162a9850487a30efc1e8441b8786106a20ac3c30829104e1e18412a23f077488f44478aae111a222c5570889112e2ab844a862b0eac18a431987560c6218dc3ab06350dce1d4837286db0ea41b6436b87520daa105c1d90415081e0ec8206841b0764106425583b60952155c1dd05550abe0ee82ae89130f142444483878a120a102c1d90409139e2aa84e686270eac189431787560c5a159c1dd05650ab60ee82ac85630774158425783b6095a1f7c3c107dd105e1e1841688330f0c20c4487878a121a286c5530a1914262a985088a0f154c283450b8aa6142a88cc3c3223146b61e091e099db076c8d645838b0633b28b5c1dd22d545361d5914c8cc7076433144c5808613128fdc63f0cc147e60728059041147de0a488250f27)) (q (ReplayFast.packedGroup 6 0x1fe43da881f056a0ae41a68e309d6700bc02683bb1d6621b43f887f90ee61e0441c845300d93ace215848b0b6201346c587731b630f6c26484ea9b1700bc2d8804d07561de43d5883700de207c2e882b5067a0d3473f481587520eb4338466d87520e7c1d68eb11d8a362c7068eef077200dc3368e2b084a3b44338c095265519b62d8804d03ae17ac12e81e50f561ecc3d687730f521dfc3ba883907b619cc338866d00de173c2e8863125de1d8440a88308bd3383c9a983a907560eb49a485670b0e15a42b585a10b4e1694103820d041e011400b801900aa095c1598db1079a17a47628eed1ce238347778e2b077616c40eb802f0bd609740f287ab0ee61ea41ed8673099246d476f45e987520eac15983ad04ae17a47338deb1cda385c73783bb0b62074401785eb04ba07943d587730f520f6c33393548bd31d4c0da8eb30bd23ba4225841708423b222f4c3bb0cd2075c1d483ad04ae16c49b187730f524d8441c8e29086217a420b8e20a6c71eac41b85cf26c619447045363805e0b1c40f53618b620eec9b04eb38ea606d4760844b082e108475953618ee61ea441c85ef0bd610c420b8ecc9b6336e46da8da51b6236446ca8d9b0bd60eec2d881d104ba19a416387a90f56078a9afc00d07a14b263e792c8a6bb15cc1595349a692383a9adc80b0ffd49f62c7927d103d4d662cc82c703cd4d5e2a880c30341289e513832b14514d5626491b51cd14d26886934926aa4d3c3a581af094612cc28453558966393420f8e42a6a70eac1d693518b8e0184106534f87560eb42098415269b15c49a5c01704194d263a981b507560eb422583df07c208329a3c5f523014d1600b80b0a687498c0f453418b620f5299fc4f9230112fe2d384bea67b19e435544bf897e443299dc3a907564ce6081868505654cde2fa8620a66b20fc30840058006001411f87bd05294cce6a0833119d54cc61d483ad263d30f662e8329187949be1d483ad24dd4cbe33d82aca65b0de4653532b8c02095a994c3ab06994c9e2cf86b0a64b1c6c35752f3a3da4bca991c6790e361aca01ec5a500794c865b18b6106f62dba98fc093049d4c762d8804d07b54c6e2d891a8a63303e409553178b4e12e401ec03d07a10cb698b8327065a2bc298bcacb06522f4298ac3ab075a4c4e02a8204a6230e8c36f882ea61f1f3c3f1530d83b60764140530b88fe139a33fc6830cfd4c26535845d19594c1e36f870896db00a48ee8b6ca60b00cc0f0530385060a1412281f90b0915964058564a6031cf43a6865aa5ff1ae409b84d4a5fb01bc43081e6a5f705ac3798508a5571d7495552f9818a031c01452f782a61b7c1b052f58d8a0c6a979c6bd02720bf2978c52d02f54bbe09b86b909a54bb63da87a6a5d70a24974c68905d94b9e10e8fc4a5cb166c1e54c31870e30c2971cf1920be08847db52e1a24e00a414c8316a5bb0a741b751758126076c8ba519da5ba467463c521da43a47f296fc331026a1aec17e52dda33a183c6ba4b518a2a14b45a852db8286139a563c515158d4b660e2814c82031ae436940fd820203f40db4ba98a5214ac2898ba8a5af14a42958ac6a5a314a42958523173d4b360068017016d4ad60e1838d0ebe0cd41d84a99a56a2ab42278a98a56b11742298d50a5470ea40af81b6a4cf034c31e92a29aab057c1b846f18e761bb437891230b091cb61298641256909ce139872d1aaa487e2288d509aab116c396c72d1a2735546b94c8b8c920354225423b86ee08ec91c47d9856a4ab415e436384760ddc3708159243e0d8c3e1c7d90fc91f06049826484e71cb455881cd24a509962fb8252832b18cc1bb823b04ca1f043e187c70fd209cc0ca92228e5b1db48ca92d1039a1db493392cd247a181430992d5251a344c3968d3d18f632441bb92828e5b113c6458d2b18ca072c04080e501761cb296ac09304a5344e68f844f1a254b4e0e5921e8e5b08ec1bb82650f821f0c3e387e904e61cb41d952d18eda4b44227845d232a2a62968caad08a646546a852cda54e02ac5584d55889e3552558d2cd155a116c55852cf82be46da966c45d08be35ca965c67b0d614b263f183b4a52f057c94b52c782721af40d087d305f5034606881ff05094b162d186aca41f192490752c383660c6a960c6dd0e114aee294853517594ab607b82aaa55747f49048706a4830f141e18506a41f03541424e3782be063a66dc44919da25da66cc019024933560b281b6999f1cec39f8cc98a16330e0d687fc99771cf439f8978996348fc0bd4c3182a61b7c920817a815f00fc0574b6d84860a0a3edc7e10fb529d60d6850a92f307d414281b3063125de06a920e88cf2db42338cd912f225dc95681cd257632ec065863d08960f841ee80a1014e00a40ad818f023213aa279c74b0e45119e5b6850f255629d466c8cb11c6e30c466d853b0a7a33546678cc3089e072c3b58cbb019618f43fe844b080a0f4c1ee8cc908ce47f441288211026205c267873109e530c66588391015630c28ffc4010cc138de9558a7516da25e44bb8e3701964b0271bce331c6e073407280a1014e06148ff8029036e04ec1a68aef20a54b0665d92bb889e335266cd2bb19b1497692e83b4a57f01048f352bd8de209241b8527f875249fa958c03b23fe00a2947d1ff0105329690491fc96db33549588cb116da) (q (ReplayFast.packedGroup 6 0x166c70240ef81de394a148c7d10f0507562b8862081df383c2f48de703a236a40ea82b71b5e38241dc80370b56079c3d587b30f5a1dcc3e487f70eea19b4436848b093e124c6ca8d9b2352173c36586cd0d1a1ea431780ef009a39fa077c31d1c1e4d4c1cf8d850c12373c70f82dd0bda399c743873906ae1f5414a829101de0bf26cdd3530b6239026cac68926a636542d88eb726760b9a6cad1a90d9e39dc0268db08cdb36a434483ab075a365c02a866d041a15cc6dc45ab806e0ee40e883a907560eb41078221040a081c98a8df90b56005c2b88d9b04ae19a46ca8d9f0f561dcc3d485ef1b49367e1d483ad04ae36544148d9e9b730bbc76082e69b5f383c2f48de71b52075415b83ab075a36bc2458e73006e0f2c3fc87b503ce07a4107822104b2081c98a85670ae236e435386289ce717a47078eb10b461a9c739820f04424c546d04e739c1e4d4c2f48e990b620eac1d68e730f561eb43b987750b9e193431085710bea083474e80451d7710cc1ec4e7387560eb40f381e3005e09646d0862900aa4d8a6d7ce0f0bd2379c0ea82b71ce636bc41e87b503ce078c01b825924de387412d8e829ce70eac107821f04424c541a88d9c9b5f36bc7044e0d8b461aac2bc86209c1317a471d4daf9c1e17a46f38da903aa0adc9a9803703ce1ecc3d887f70fbe0f2c6d78ec50c12387c7048dcf05c238347338e871d760d5c12d85310a5e0e72704c5a3092a126c75b8ebb0cf22f326d7ce0f0bd2379c01b81d5056e079c3d987f707961eac3b983ab075a16c42e7864d1ce6041c24a849b1c1219b473f8045009a08346dc8daf0ace15c438d86209cff11441ec4e098c9a383c2f48da903aa0eac1d68e090ace15c431082ef05ca1c6c99d8ed29ce7383c2f481d5056e379c2d8803703ce1ecc3bf87ab0ee636a47398dc11cfe19b41718db89cff0eac1d68e7f00aa08342b98ec105ce3834764c4291c993b061d483ab1d6703dc1594e7f9b7238346d78423046e3692739c04d00da11641ec4e6d826e0404731d13d029138662fa91889c1b168c7064e17831a049a706c3ab075a0b8c38d86ab0ae63826103820d00aa08da6f7c5a3179b1c6c355432d865a2f326d4d3291b51362e01b8d8b03cd36d6026806e9b5338c41d58aee8f4b00cc0a3821d25f91826133926e87b715e435642b7856a376415b8df12656398a15bc3db056a37646f582b7265237b2258c67901f212c48da42b7856e37ba1edc2b50c120f6c15f82b9265239ca336c22526290f6e6ec8e711cda0f6c1078221262a366a1edc66d006e0f6c0f2466d84b249bc70b825b1cc10f6e2d187b30fee0f2c24586b10d5e19e438d8e69091a39aa0eac3db03aa379c304c2b51bb20b1c71641d59c760f6c0ea87a51ca6182470480370cda36d498a8225041e39fc0f386cf1b171eb43ba931a8cdb00dc2d8866903ae0ee402682211b163b243b987a907960f6424c8493086210247718edb1d9a13e49a746099ca6379c33483a907560eb46d4820f0442081410393150cda005c2b885eb04ae36520eac3db03aa38147368037267637e476b820f1c1907561dc935303aa37d47338ec103a200dc99d8df91d6e083c333849303ce1eac3d987b10fee20d4436869b0b5618243d441d59c5a4cec6fc820f03aa382476d80371c1b124c6f1d26303cd07566fc820f267616c41dc83a907560eb46d48dfd0cce124c706820d0ae215cc159801f01ee095c6dd8de3006a07542f59203079538361dc83a907560eb40228017003201541598d910af221b412b87f11bc607549b04df987520eac1d68205040e00649ae4da9806e07442d883b903ce325c3d987ad0fee1dd41e5931b0b9e1a3430387a887b70ea41d583db1b5238b46fc8019056619ec758842b1ddd37e66fc8e2d1c760ea41d583ad041a15cc15980f7040a083c99d82b50856382476d8ddd006e207c700c49524c537e67168dd987520eac1d682ad055615cc00c820c9b570ea41d58eb1265e398a6d4c3a907563aa47028eed1dd239b401b933b0cf60ab41708ed7056a3764748849504c24d0a1edc3db1ca520b6049825687b70f6c6f38e3b1cae10947218815105a17ac709482d884a390c33686650ce60eac1d6882d041e08141039315002e15c46d5841909f210bc6d7482d902a00dc1d583ad105a36546d5825d03ca1ecc3fb83cb085e122c9b28dae905b0eac1d68055041a15c4724842f267e3932336c425006e0ee42d581d7075220b43d387cb0f6a3694107881f03ca0ae412c825d0cda33b470c82251b2936969a983ab075a08141039315008a005c2b88da51b52105c21888388b574d4c1d583ad0b5616c410680551b4919b63a583a90ea60eac1d682590cda15c4301820d002e093a336c3a9075a096412e82511c250f6e0eb935307520eac1d683db041e088410282071be237d47068e09008a005c2b885730b560ee412b8de30bd610946fc8417086220e43e58e0110590f6e9a9866d07b61e969a98e4087b73acc6f88e09084a37e42d883bb03ae20546f185eb07b61e943328e018ce637f41d583ad085e3804254936589f20254243841900324d8e2b8820c87b700c42d8804d0ff61fdc1ed83cb09924d2624584ea9d6716c4026802f1d664d243d587b30f5a1dcc3bf877526ab20e403684590b9d4d2640f932b857e3a0a764c02f0756) (ReplayFast.packedGroup 6 0x21635387c90772122c1d680eb022a05d425a84a51da619cc14a829306ae0e1c1bc8e27010a321a2f3c59b006e370c73082d501821ecc3c685e702ea1e8a15bc3a9035206bc1d582b683df166c01b848b03de1e9c4188e60856f0adc6498c95031e14f41bd8c988f4f166c01b848b0f4e3a5c418d26301811e9e6e08e3301d619a42cd803701821eac3d987b10f921e3441a829510360e1c34d47a3896a39aa2f3c48b022a03b42528e6883a7122c25284b51cf239ec28f81d28ac72f3436941ef83de370c16d8e70881b375c2178ddc873f007c059428f8b3219a40f38293051b1f243d5423d803e095a0f8c1bd253d07be16382c51bc1074e078867308dd02260448e32811b4d5c418408580de074c1d483ad03e207bc3d3800b0bce021412b40899bce021c71d8d7f05ca0bb47168689011a02246e041738bea18a2044c0370b360ad406087b10fbe1eac3e487bb00de03ac24a849b051a096c1ab828f234a0a542b18665047a08fc136808908560e7c0b986aa873f15a42d18ee31d9a4cfc76d4173863a0ad437b839d021605cc4288d870e363622146c28d102a0e7c3048e56873f1094721428d893612547118e270cf20a34355871b085638a2146c5690b464cfc71484251c4103060f4825904b60302046c2b50b3600dc6e08da5011a07a412c80c1a662384a046c0eb056a0ee403781d3073e0eac1d687ab0f661e3408a817302e205d4641837919ca321417a828d03e207bc3d4800b0bce10340608daf011a35f43d14c8380de074c1d4839f07560eb466f8c831a0e0bd40f7800b0182345c3b28af91a293696075831d056a166c01b806f07520eac12d835703d2337c68387b305ee1e3408a81731612345a6bfc3a91afe36a46e182bf193a0d5c6d24da98b3600dc1d482d5193a32ac1bb93429aff35fc6e1849f1ce2126c73586af0e3610ac7374d7f9afe369424a849f093636c46d584251b5136d61bd8c229b6318247158e231c4e168c9914da99dde3b6c71486791b5236ba6d5cdab102a36bc9528ed09b5738ac7118e271c4219e499f8da98ad21ac26d2cdbf1b4320543048dd3084a37726bfc2bf06ae0ea41d58c9300de0bcc9948e30979b1fb442e4b5f83860ed2584c765160b1b4c42e87ed0769214603783a9073e0bd40d087eb160a2c243b283b48ef715a4303c5790d550ade1d483ab192632541bc8b5e810f379c99d828900de021c2c382b70b3616642ca8ea11b563ac475682b505be0b8433d86091cea3a0c6e58e1d042200cc303825b260a1ecc3c6877b091612445e68ea48ef7044c0a384011b411a6600b80b281df004400f80b0810f03bc6e080871c764cec34c84951c911a66037803704220b3c6f1460781ce1dea043ce3b01de181c043462f80963652043cdc10c5e0b6c043462f87520eac72d8e310cf60b7c1564087806e4cec31781e91c9235fc043462f84b24cc4709825b1c65021e333849701da0ef403781d3073e1eac3d987b1100e1e3441a846d08de451c08986990d361ae409b86dd0a4205540dd87590dae44fc42d804b0fc20684005808709ed03be3038e3b07560ea495682dd056a01bc01b80ef10a21ed40f382111c6103be1d583a9255a0b7415a8ec10af2199407b880126760a2401f862f1b4a36bc077869b1b62386c37f8da91c4d36c66d884011d2136c601b9263105103be01b806f01de08446f14daf87520eb44164da9831a12dc0934da5807e122c6d28edf091a385c7734da5891600fc24984991c2e3b4a317c3ab07524ab416e82b510024cec3178e5b09263922317c0371bc601bc10882131b39181e03781d307520eac10a85b31c760ee401b8da510023b0407b92ad0cca15e42b582b5103e1eac3d987ad0f521fdc3ba803f00de16cc3a587430796173c24586070c9a049c0c687210c4218ba6d2cdc11c76369401b806f042a207c99d8e011c9136961d483ab056a0b6c156867b1cb5366e2d8804d26a936360268eba8fab16c43c5c6510b9d1df603691b30b9d00161ab80048d9716c42e745e98cf246d2077c3ab1d02200472f406f9c1e0eac1d685e901de46c4114868d00de38ec365803700623642365cde70d960ad416582b91bb23982365c59b07560eb42de820d003200348d8820f03ce1ecc3fb83cb0916049c0c68ec880df01bc34686cb1c751dee076877c8d970eac1d691b1044e16f41068019041e1b2c6e080370b360b3c0f387b30fee0f2c24a877b0efb0ea41d5933b056619ec76f477b87561f52365c3ab075a46c41148227041e4d4c6fa8d911b7600c40a38db50efa1e2c365877b022612546fe933b0fab0b94577477b856a0aec6ec8dea8d9703ac0768deb267637f2037c68d07560eb42de820d008a46c4107822926a61b2c71d859700de37d46c88dbb0062051c24f8db50ef60f2a037c06f0faa051c6e0406f8b2e00dc16881e70f661dfc03787d59b1a127c3ea46cb8d1a1b2c71d47d58b2e1f546c846cb87560eb42de820d003200348d8820f044e1b2c6cd4d9f806e498c0f24d95806236526cdcd851bcd36561e5877b00d936162cb87d585a21b3601b8de28d971a24245849302560b9c99d8e488d1b0eac1d691b1044e38c2336c331068630d2317ceef09323b8a2f6c5710c5116ae1d483ab075a09449a6824e85fb1dfc6da40ef8bd203bc15bc2b70b1e16346f842b79d52)))) (q (q (ReplayFast.packedGroup 6 0x1aec19886d6a6f30f3435485a8a6ef0f74325537581fe06da89ad1350fc94dce0b58163090d4dc60a6913d0da54dbe0a18318a6db00dc0f3536b8e8e1cfc3915335a66a1eba796c1bd1df30e4c4264d8790321f922f3c15519624b020c9cd871df20b147964191902e3e9a0bec17d032205fa0a7c7470e7e179a0a5c14f0326052a9b4c19902f14d9e8d6919904fd4d960b186b49f9f1d947e7536394ae29449b0c45514a94d76588833d1a814d5e5ff844f1825497e1a28b109feb01741054fcf8386497a7a5cff51e960b247e75355812a02ca9a9c05309cd34a669d844f1a514d3e0b58372a62b0184104530f80ba4c52785cd871e152aae3b281c3261d2a5e54b844f15554d360e19304a6771e4c3e8885705f6052416486d2a65f1d6434986d2a6570154029831aa6470cd45de5315860a082a987d2df261e0ec2985c32b15b93c160168f04a60b0ec46e3cdc70fcd4c0e2d985cea5fb446c0925179a3b645e43f752f7a36601b2900c6e124014bce09a8e98a5e31aec36b52e788ae318a96dc49f1b294b2e0af836ea58f182c5e5484390ae210a956c0c904fd4a7e13c864a9b6b36d4627d29f071a0dd4627529f98820e0462f529b819249d60e680e4a4d7024c059412d831a04b2930c6bb0f9e4552902c0fb055d480e1b88d5502ce02da6dacc331b6a30828fbc039016547d65e3860f183546a65fc839b166939ae0758e6aa2ab21543694c9780320aca393c1d90e4d0ee61dc8c96851b19cc14642b785820ada5b6d30d16d9454662b9302a287153c96346f18e8e1bc289fc1dd25352c0e2bf8b0289a304e42684175892205d23c5c5890f150a3e163828e9b1716346c547a5859e1e92892c1bf25e121d698a88749d9316dc76448cd837e233270ec58f1c3938ae0198e2aa16316348fa4d8d87523632856c3a726ad3e9e0ac92608ab3152c2ac4f9b8ec621ba760c13f1d8137660178dd88e8312fc3a04f798d7e4c2a7bbc38725ed3bfe0de927490db0ee443647ef8ed61fba3e0c2670f813bd606591ca9ddf154c8924eed9dda3bbc4dc8379121d3bbe1bd839311e13bb64cf89d3070e23d2774c041242d213e24b884e9dcf13e420c4ee38b6e16e43aa4edf8cf60b7c3584ed38a723b4a17dc6bb05f53b6e0498ed7811e0a0a769c4731da305842844ecd8e9a1d1c34391d29d9317c42ce85849d8b016c0db4ec183f60c6275dc22325cd3ade0e680c7036d3ac62d981f29d5b3ab416382c51f353ab67bb82db21593aa675490b105b63de2754c2c7058a3e9a752c2dd031d39f60378215042239f2750c06f0426365a74ec557019606da74cc1c302913a5e0ec83c10b8e462a466c51723f9232e46588cd0b093a46748842f084a438a748d0dd084e436a586ce911d2e32ac0848b0c9d2f043c0858af09d232af45b1810d17113a1e1ba837916d13a0e300809f0a761062740c661046218ec1064e7f8c82161273dc67b0d5539e604e84ff083139de049825499ab154c66a4e75837e05e2739c32b06522ca2738c763020139be41587ed22ed213e01982db109d39ae33482929cd3099c0594e678cf61ab2730c0332286079a72fcbfb180a11546034e43a3420452720c101101e2152715c2cf03cd38a625e84ea9c4f0b7c1a64a9d9a8e356c22b8a9c9c47116c2288bfc9c4321443fd87b282eb0b640ba4e1f8b4e4432268d2f309a105d60ba86ff109d387611081e69c3715e42b586288f031e044014e0f89724afa704c04109720f42700c8370ee6458a6fec3351beb052490a83b09be3464c7234deb824202d26b8c5131ae1378e00f812490e7012c4394de181ee04926eec433009d37662c791509baf17dc12a4dd383961dac90283b49b9f12cc2a04dcb8086479a2dac67b01ee0b84158440d8b3610321ecc5530aae464a027c04f0b6a0f62427c667109e451a3a0c0410966479c3a047f5838a1dde3b191fd23a21b5a3a4c137038a1d748fb91fc8017012c00547418e921d042a9871f0a7d17b63bb87f4899b159c2f644cb8b4a130221dc67b056110e626684cb087610e48e64b1788b62c5a6e3c8570dad370e93487049b83010c25d812a909f213c34d4b2b862e0c6414d8b2583fa1612560cac116562c8c2968b249657145c2908b2a9b7f1fcc2634dbba4d21c1a241c0f909051fce1e287f29b6317d42094daf8eba1c326d5c6f302d60dc26d4c75f0dba49aa6d2c5290da647448fe4da183b208ba563d1d10da52b065608ac7158536363b691549b0f361c16382c91de1361e77a82db1dfd35fe37385049a2f17dc3124ce58d86161266fc5f5082d326612985710411324e30084188fab16243ea927b03c9321e29f81610a8d321629f85471907058428648518b6201341ec48318b623632237c46f26b620e22e8c5b10ba11e9e17f82ae8f471d1439e85e78d4a1c7a2afc6c725b5103601b81e885e7091c0b3836a851b03c415f8295051a07a215bc03306ae03ac11f87bf0f761f343d582950abe07a20f7c2e1259504b601f812d03a7007c05b40c185c64ca2044c4f9238d02166f38087011238ec0f785e7010a0afc1628dc6810b38cc2f3859b006e122c03783ab01821eac3d988070f1a021415b82f31b8203ac08a834d03a5021601b859b01821ecc3c687ab0f761ed42f380851b4236fc12d8357234a374c3a581af094a12d428493470819) (ReplayFast.packedGroup 6 0x52de1c9943ea68b00349a2523f8e8e1d3491f54b5930a0cac45e54b38eb234fa4e8c9d106522662652c52d194952c614b82f2a95f168c31054ada6ea0bb2a55c69f05360b9a9bac7530ea203ec9ba536582ce4d92a54c7690761529e18b8225063535de04d947a9ae335c46bb54a58aee15f432554a38eca0ec2a48c3c129214aee5c58d0b070e34fa6bbd2bb1aed35c695d8d70a9431294284549f81f2049aa27c0cb0be2111c9a384eb289e18842f0949d8b4a100aa27c7470e7e14dca27549b86f250faa4cc403292f16fc1f75495888e143428583dd094213aaa49c67b055d52461e193ff291f032c2234b6b96d632bc686837f171952363b187651a75522e22d948988a22e4a982c7652609521e0638062a8731d1c3a68479287152163a3836f28f5457e017915ea72f2c041958b10a6674e5c999534d8eca4d32a41c02f22ba0782a40c05d28b951fe1e0874d045a3b04030945c974f14ac2898ba699f31ae435d8cf8957b072c55e547d9a762aac67e4abd837e071455e4ec19d824b82a3dc5fb04ad4d769ae8caea8f3031c09f80629947159c65154778036005c00681fb224e018a254c4a9090d51d61188237068e51726a1cd43171a0e1c68654738e8e1cfc34e871ea8e31a7c81549679d822c0a462c8c52226119c1a188b8918b259c4e8833d118951be0ee8585054e493aa36c37507160e345c25405834a5012a35cb0f03762e2a6fac1371be905fe1c59423253a05faa34c5b70b8208c2694cd2908b611446934ca38ad2192a5b5d46916d60de4651546987160dd45c053ff8aea4ffaa2ec7530e8e1d4439f945ca8cf17e420b54658ea61d44a31c091011e06da528c45d089e29429e4c091279151862fd8252a8bf026c0db545da37a0832a19d43318ad516e2db85c1046951660c080b69d03178c39f83e5046e0d1c74052b383464acaa2bc297236e51560d58316a8a717e48c45451a59a0832a27c6a70e4151362598720a8972724a24c44f137d511e01f80b7288b007c0935443a7e2260aa20c7590a5247f2a1fc3430a5645e2a1ec76526d30d0c9b4543b82620c6aa1cc69d0d0d48062a59201119920ce349876310652be628b815515f150de1e292fb1415486690c91fc9e1714b47859124a6d30e3c085853126d1398e73186d699d70cc41a18ceaa86b19e407c82eca8671a7c38f52cb853e4b2a9ebc53927ad50c634f8686a85f14dc0b6533b826a1aec99d4985918a0cc44c2542d8d4e1c7aa15c5cb046150a628784c6a84f13ac3a68143284e157c1e08c5703b2077418d54278c86191c3a683c52796315c0ec831aa84b24bc8e95423837a0e2c1d8542183b208b2a0fc5e3046d50766d58540a83715cc2bc864aa83304241c59368903315447d386e110314da60dd9369076114ce08581c3072614cc42693698fce1fac3c9879d26d1505e09a86bb2741505619a8466a82714dc8bf53918d4e4e42a08c7470e7e1c82a07c44f18a12d1e5a38b4306f230825a3c38b06ea2d1aa06c6ad0579502e18b8315027e0822a04d3931689501e8a684eaa7db1d7408493eca80b06cc0724c25889e3092a01c44f1695158e1a192b50d26158a8d5c759235550060838176a35706fc8d553ff8af6192a9fec74727de35529f6c52d27d94fee01f8124a7f316fc20153f782be4fd614b836ea7cf1a9c9f353f3810208d29f8c1d903ba0c529f7c5fb25a94f9e3a3873f27cd46ae1cc91aaa7db06ec8fe882510461e4c3cc9369a6d205228d5c52d0d2620ce8d591fc9033206441953eb8b6e17929f4c081046d4f9e38f93e58be2189273fc6451cfd4f8e14f836ea7c31d6434886d2a7a3050c9e8855ea7bf005401180b6a7bb1d4c3a8911b024d4f6e19a8df4a7b30e645a453d788ea3b429ead13d1d3137d60e18df4a7a71a2408053d18d0a0c6a9e7d3cb0abd37d6084838b1be94f3601f8126987b1d1c39f871e8cdb19b461e53cb83ba0f143428584916b22cc45a8584928324fc4a08584a793061405b53c785360c5a9e2c2a506dd1cae0ed81d925591b6633c86b08dab1b6439586d4a7871ae436b53c186f61b7c3488706a77f035c0db51ab904a208c42b88410da61cc48d553bd812e094a9ddd1b50a1948fe28681ab09cd2d6e086810b16b548664118799243105e691f8178a7731a5c23353b7801a005c0e680b6a76b02049d9c23108064ec627491aca75f0e441a1884c994b3294983539990ae21049cc4daf8d2636ba9ccc69327314eb6250850ca7574eac1a1833715b54eae570833d18454ea60768e60a74f0e4c5a953a58bba19726d7c7591b5d47e691a91f89b5f14a40e28daea74714ec91753a19cc61b4a644c45d08a632229cfc14306354e7628684a10a8d4e6e91a9315080536be6528dae973b4e6c5ce8b6aa73704240858cc0973b04345ce518d80ca08c27e9c46108aa29827a5c1c503822952785d18d23f93aa67548f4b1fa63ff23c0c04d263a1e04036419383263c2a9ccc7050e621b4a7e9c2c905b63f4a9cbc3430652340a9cac1cd1d394e4e296839322f14e4629e8720a71f0d1c177538d86564bc29c5c347045d4e2614b91b6a70f0a5c8db938583560c6a9c1c13505f548660df838324313d4626b93829e973aa47a84ead9d5a3d2a9c1c50d0a821c829c0c84d24d24b0297bc04d25ee1b2a9bfd11b02894df61b281b6a6f7)) (q (ReplayFast.packedGroup 6 0x1504286847b029e315a05cc08101712c06210842b20e92aee12f904704b63f1a336d50326d1097681d906f04ba3ee211dc7470e7e1c7c0a79474817302e40e6865324a652949ff873f187a1a248c287530ea21d349599405014e02840558eb727fa34a4139866d1d82517411a85cb04762c04195845b285919b639f8c3d0d12461418e834704765174a15423b84e6486436a81cb038621543eb823a832b19b457040b99896516c3299491295a4acca488c4b0e7e194c3a38e7324461c8c65193e70a1e516c05c8ca327de4ed43a3873f09d61504886850d09ae100c2e5871f0d1234a40ca94b51f3e522c1a18abb28d341a420e9064a85b11446775223a80a4acc32987470e7e032c911947f0e39488e3a3873f285a19043a3874d09d615041ee92232929312e32994912936328c6259469225d312ea4d831d0e7e194c3a393ef276a51ac34487231896143c2e58d29296b540c90c8194a93752443298645293652b60a7912ea93739cca35947f8d4a51d634f8e7ea8d7194c61e544f9a160e0c62c53c782a607c2978d2f11a814ed63a3873f1b561c7c39186a70a814e461988ce2a61719b49858ae6a717042c0dd8331282d2e9e22d8ba6a6d32af4a3552f1a91a210a27dc7530ea2050c27d855e832b2e3c8e48c7b1ae618340ca52198eca53a41da4f9f8eca2c948e48d5b164e31e49b48baa964b2c945aa837717012c061958343160139ce0098021016d33fe0e58aff838623424e8ce7319fe0d0c57f4985930a27427a8cf9f09263e5a73ac1550a2e39d2329c5f10ca618fc064872b0e8e1cfc7a881cd010202ac05380a10c4a15b4352859d0e4208c40c681f7295a00a28b3c76907693d46329872b0c8e1d347a880a90146099c95681f503ee459ca7d4985a96a0d0c4c242f98d760be2422c84509d5459e2bf8027077e0f041e280812566501420191af09ce089c15984eb0d4e0b9a7a8c6530be219248c4863f0c4a1a942d2859d1ea1339e96f8ce69ea3020411882790c92191c39f874725664ed42018f5126cd0a3e075828e9d031a9c648c721096e0bba329c6530caa18f431d87530ea232448b380812566501475b92bf08063a041f751678e8e1cfc9c84c918ca6187432a8c909a1b459c7b54845a47e1502329c5f10ca621140558624908b0734a4887530e8e1d4439f856f19461a940658721014206140c680e5036e1ad407d82ec8fd303dc0934653a9221cfc2f887470e9a1fa468680a9108a020490c940528d2028c32580cb0ca62cac76494fb0d3e0f843908447289e488e99f84e69657116c4e548458e9a0d1c9f8938a8fd352442f8874d1a1a187c054808125665014a348adf0146099c32591af0196494c0dc92190fd208b40ec945d1d9251fc00c94d1289e1a1427347e98b961814316831d044e52e4a7d8b2b22ee1fa44228b731432241c4d9949b11a92cae48189af141a0de459552198be20204a34864b28ea0f84201944f09d24afa686c5f10c4a1674648c081189708c411b8347259a5172329c5cb0c0a18b469d8d3d161e33a43b083310ca5210e62d8b8d1086486468648438a562e32329d2f11086194a45dc343065622ea583cb0716fe0ddc5a94b738ed2194a0cacc9118f635cc0ca8d1e96571da4329884924452c961c7837918952c1e1c7837918912c163b286bb1ce62c12576c40326ee13aa11dcaed15ca2c8c11d8b0695bf0d1c9f88b2a957f0d1c9f8814326de4f1c5924abb871e0de456f44cf8d72133a09cc7d116e62aec55f813905f52dce3e8881327064bfc5b950e3a1c610a420f90daa1c7438c20e90dcaa072af40e181bd15855406a80837b07262dfaa80cd2106f22eba0bcc6df02a605e438454ff848209a269ccfa71a7153f63238d250d3e5332a7dc7470e9a00a4a66869f05420bb4a7cc0f90d0d34963a3873f0e3e053c34f8c5699ff39cc67f4bb588b6344a4e8c9d111b12e0e5da837b07262e0a5dacbb506f23492a7bcca32145508e23a8546a26b0e3489a9422a9eb168c73353778b7e4ddaa79ca3d152153c65388a7714724e4c5354d778ea61d442fd82571aee025c0db436185f606641b054ef8d22149495554ed8a1a14faa75c69329d24ad289ac535226953a65e686d4a9cf2a441cc8a6aa9cb453c2af538b8ea61d1c3a8873f068e52aca668ec9237a4e2a938c56b214545be3ac916e94ff1f5c9384a3d947a28fc1c38a7ea9c70f7427354e18d3e0bb2a6fc37f07022e42a6ec2a105d952ce3b294b2a9b700e405854d9812609a20bfc10902fd3ab628c88189d5308dc18282308f03064c75487811d5928f61bd83931479353e2298d4ea9af2f3408054d590aa4cbaa69c3e10805428e2f886209efb3df485182c51fad534617282e70d42049aa67d2bf080511fe23c847f09d553362f894cb8c3e1612a64c45b15194dd69ba80289eb71d4c3a894811eb60832a63c50d0a8153163a394710c3a053c8e954c381de4fea9e7c64107ba4f3aa60c401045951560818486a60b4c14a2a8a8f067a28a2a2ac335066e28c2982c46714d60d0c5124a7d852e51541b74a798d760cac9824a2794fa289c1a1833114f129f65478a31065229f2a5fd4bf071a0e4c51c54bf948e0e2c53b512f8ea61d1c3a8873f0e9a09a438f81db0d3e39fc2fd912e87d70fac03154bd8f3a05f2a5dc013004202c2a5cc3e100c5) (q (ReplayFast.packedGroup 6 0xd443a68f811f6213ac27d94549ffb1a9c16f8f809ff7374c22d8bf49f630d447c4c55f09d53e061a8939f09d53cde25183d09e67170494f4be797ce3c62788c58f009a4572786cbbd15920d0c5e44b73a13a2c1e79382211f8d194e5838652909321245b94d2597e62cf41c78bc4969b314c5a6837918892bb68f18cde9577050c2754931881a166c01b926291c33c441a843bd8b2e3ff20a7c7470e7e513200ec0b90e8e007431f83bd0c3a51c4815814f25665014a19874d0146238418c82b501b221649b448e185be521413445839efe3e242498f80877b0ef405c9405056a03643a6858311c24da418c88589233087478648e1803a0ef49d2863f27de18ec31c831d26d6143c61e869f04ba25046e989312849160e05c801d280a4acc31f88e125d90ef600e863f0c7602e415a80d90e9a1954959940511c2160c97683bf0779160ea0286550c7e18ec05c82b501b21d349cd840307820ef61de858306a2216482f858f1f6d23863a987511d6e4b322c1c35110b23c648038fbf1f6d0ef618d81dd0536479200ec01d0e7e2aec3a385830e46143c05c83bd1a4a4fac353869f01562bb4a4894ff1e7a238448f81cb12312bb613485fb03b602a41e893f90b09007655d858301720ef400e4845878a0f0c422401d8b8209a413c801d225d160e05c83bd1a4a4fac55d80a90d4e0f4405182670b064ab42f88aec8b0702e49f586a70d3e07642e094cd1e6e509c2c14d25957634947994f37a92217c432594d329f53cce3a3873f0e3e099c95694911e661d1c39f87210e3e028c05480b9096e0bbc176835103ba0a64893829b249e4be4a6685bf00c53cce3a3873f0e3e099c9569491015602a479987e985de1fa41734f338e8e1cfc38f80ab014602a405c874d28ea0d44893947f05360a64a66924f0b7e51e2692c7470e7e1c7c3908d251e4312cc95f4d2595761d1c39f871f04ce0ef405c93eb1a493c4e1778f1185fe0bb2787c71f097e1c8a784c59921413bee7888f0f1e123bec10c8f009e1f3c3c10f82111e253c3e7878f329e232f9c1118217043a3ec2692c5c10806409c9cd4be797ce3eac10d8fdc97cf0884109901e9577460c1de87470e7e2aec02083d10d4e522a55dd18325b64dd49dd8be7031a06148c181cd01720ef49f586a70d3e0ad42018d251e6e3c4427583c10142029c0b783e509ae00a40738efd1e3a3c948a28ef31e422aec24a8e609e6f15f45764f118d3e073469293ef0d4e02e427583c10142029c15a80d907ca135c26f8029020a097479b82df05322f2448a93689a4b0f043a987510c92032462b81b70036137ca4b4be7877a02e48c1937525b64eec28793eb0d4e4f7c7398d2527de09749da8be71e223cdc5c788430b9a3c925f3cbe7177a2cbc5e290291775164e2c9858d1ff543ee2c785950b3643ea9ddc0b90b824eec0e680e5019247e29ddc1d927be4b3469292eca6eb460c9b552ed8b82082296dd1831879481e850849f1ee1460e1de93e49e1f085478750d5894e527a813c649204d42368c185990b3641fa813c5c103b21d1c3a683c126ce448462b84d7053650c21dec3bd0c3e053a7f0cfe1093e125486a4fe1a196125c8614be796722f9c5f84fbf84264dd27d6cfc708423efa34dc6690d353da6830842b20a93d5e27384ea877b0ef40a74c4b807e12aca4f43bd8d4a02e42d2859d18960ef279ecf371e4a2aec77e4f379e6e481c7d44f378442084c8094f35896e1c8278fcf25043e3bf2625c5690c9246243a3840328c20734966949709d2135ca238c4b28b6328c5928e5f1e3e08847e18fbb08463efa592cb252129328e7b48f6d08463d92592c497093e41da1dec59d0b4a02e42b4856701b21f0465180cb01ca4acc201939b037207349bb843d0779074e00881d29577088410a8f0c877b16942ce874706e21a942b58587056a1cfc390850f1e6a12dc25082ef063a0ef47888b8f108617348464843964a2aea1dec8431e36419401883bc90872e3c9fe87631ba6116c4214f35a8d64eec2a04f178cce1a6a788cf171e763c0c10a8f109e2f3c5c7f2821b1f593c5e1098221204d0ef67ab8f3d1e763c0c79b8f351e223c5c40f85b303a20ef433385ef25d93d5e7ab8f471f5a3fa496d8fe09eaf079c8ae87b300961fdc7ab83cb20414b6e02592daa6d341848038f191f6e084c9b45495a00e3c641098fb6a91712cc38e5045a08a41b412d8fc4a11b423420e907aa8ff0b9c18d8350a8eb00940ee812705d951ae38d85410a1a03e408182eca8c35014959875301ca3a740648ca29e3f3c8c78e84231e3d516e846907b0846425aa27c41d1f7d50ae352942aa8671d4c3a387510e9a0074885542d8e8e1cfc38f814f28571a7c8e953ff86f24f1a9fecbf3167a0de45f453e78c824604a474afd86562bf29bac04b22b94da60259274a5e309e4a3052758b2a4576017915d03cd488e0ee9374a08f0134025900c8d0b1a14a2a4ef780663bda7cfc59503cd2e362c990fe8ca7513c5c540b98172194c91e4abb9a762e340df92f081731cfc32987470172190c324872b1576349438f8723015646241e286a70102312a55dc0811575312e95994c6957702e406492751895097655d825c98971cfc05c872b0c92190c329874725664f7c966918918961784a194c4b8c924dac62584e909665262625c74709d6) (ReplayFast.packedGroup 6 0x392c727480584b220fc70188051d1d20fe2fa8259267e535c6ff880585ae34323d7c58b241a00dc6f446118aa215342a7854b1ac20f746a645a18c4a18a431e876d0dce1d5435f8ce48b2315c43124561894636b2231cd7b1cba1684a658de91caa534c210822108c638746ec915905b609647458ee9031a3722231ce550ca2108402085870aa2152c3d587b30f5e1eb43b98807100a20fc3ba934108c617542e780d90ac216441f88eb48b2315a42c38095267e02cc12c86110b221a442358e8ca9a710b472754cb9af60ff46cc4e5987e2369a72ac5a51cb1382e00c81269bef0fc476145a19af6168472a4d7b9c7a35ec6fb4dfb88563b926fbc4291c9d36f616d8e1c9b2715442a7854b1a9135eea698e0b1cba161ca748493241a11ac0158031006a20243e59341083a15bc2b685690a9235ec6c98dbd1bee37ec02b818d012a462401480f3299553a6a6985691bfe4cfc20e8dfaa9a7534c72e54d79d164cfc74654d3883a39142c38037241a15a4725d33f1c95534624f84a129a13b2e27c841d1d95382e7058e5ca9a315342a58d58a38f12ac8e3408989560222906c4932419382e7058499092610ac20e94d09c17161c214842b083a382ca68920d8796483423554d18ad253342ce8ee11d964cfc76c54cd9dca3b3c99f8edc88d715342a7866708d5382e01b8e550b3a382aa65c039230210fc04a84ff036e038c05854c7812a00a2a5ac08f012a1ff29a0c5510a9e4d02715c21f1c5552ce07c8028a95b1ed46ec54a58976372a149c6730525164637e85910c21494630a9250a93717dc3144c93813e324a1cfc011073d5266009802101654446888820ca92319fc156548d802e03341059136a7731a449dc548ba2663b5c20b467d8d0219f43aa547f8d7e1d5434084e6a8eb0b6c730547199be44cc76b546b8b7a082a90ac6770cea1d5273ac1c70eca535c1da466f822e04748ee464f838e0ddc1d942759ace0dec68d40c3818609d2276c3931ce911be3b581cb076a1f9c42b86b90dae513409b921506861ae43b581cb0a960e8422a864f1ba60ed43f387e30f26204c4178e9925fe4bbc33784ed01da0134237521586864852895c7e710264bfc22b86cb225620e2a32c61d0cb9518695c8148a8ab0cfca2a545b8c2e532aa2ac06b242b4b6490a9176a89b04dc35c8765076a1f9c3c9881310ae3a6497784970da550ce90a9166a15b0f7464544f1868645da269c637074e15343f387eb0fc6204c856882f09e2134a986c021083148ce2918dd2992318f43b681cd246501ce06583f91de901c6039800100e121164228c91043e08647d4441b8bea106a2e1c5c30ea94506986802923ba0154142511d83b20a1a34bc1c70765146e34b851b21dd044601981e722820442303c5a30c0e188a622d11d2866309c1ba8c44a8670e241bb8c9ca23b314c88e8caaa8633ff483c909b093e3db2a17c49b20ed211682f88451f6d371e6e383b4a84f41e484884951ed9509629e8724a7f31d1c39d865aa7bb1d1c39d85df0cb54f5e2eb85dd23154f4682a905d085e41829ddc45b154d4ed63a3873b0cbd177e2ec85df23154e8e2ce85710bc94e6e1bd8b3289f70f0427d52dd813e19c496e8028a70f2e1c68283871a594e0e59a8bf9070e2f8a5d9c37b17654aeea8092baa6eb127c498484f8b32213a1b1c1cb06c520462888810a6df091c8e04f338bf63cca2c9c59b0b25312e0c68c4a971b18145c653698ec652ca9abc76129194d4e3719470a6870cc49c153158d8e4f4270ec02f1c394b6e37593d6a5971bb4965529f8dce4e8a911c6c726dd3de62e39314827b04f47bc44398aa210e26d2c7591b49451602b93529923404c1088fc490eb1c6c1774845842a401a27dc5bf0b0902e600e840110ea13ec03e807701721d34648914510b2218c9f892e10126211404a8fad04ba3c3410f82112025451600e887507fa13ec7b4512f88424302422c73f10ea1d1c39192db0d4e00741fb84fb00fa01dc134809301c2038c055912f05ca21149114c91803a21d427d8077017207642e092ed0c864b6c352869f0b0a0f0c43190610842416243acc910d4e007427d807701721d3443a84eb26de216400e8c910e3613ec353807d228a187c1e8929e9f033e045d64c9189f6451417782e701ee007403e8c910156049a8a2c01d09f601f405c874d228a186496d86a70e360f4494f885910c64fc4a15529fa53e417296dc01d09f601f4a0882e705de324470bc0f71c2d4a7e2149054a28b17c48a2929e99231d1c39f8c90a53f13eca0882ef096e0634a2352638802197283ac429083e41d280fc5f9082521d63a387510e7e407c43a51e38b6e192a8c1c59d0c4945163528624a25f00ec9ee509580aa4bb2814c51f0a56356280fd01f25d9343601b9342964b2c946869094a04f116c4214f359e6a41b2711ce2326ad3ff67fe8f7309323d927fec49d093641fa79acfb9042a402227dc0b9003a0384071807707ee409c3a3873f0e9a0d447fe84fb02860c042758f3505d913ee3a68351270e3ff43a987470ea21cfc0db9465063603fc14d872109f60614a17502780721d4c3a387510e7e21d42e0930f25da0bfc0db901f0e8e1cfc1768721030212dc9ee501f8d4a1a7c35394269f630d045944f8186f2347a670c5c1040d2126424916696eb2dd41bc8ce089f7))))) (q (q (q (ReplayFast.packedGroup 6 0x2034661423b9afa16841f4848b0002152c1ee84472396112c11d856f0b022834358845f0172227a11dc3c3000208ec304867909f239fc40486118b4e2f3211dc41107860f7464586e7091600042a781ab09b6050ca40862b0a123bbc015871b047644ec6c0861108563a6c7428e111b9a458c01c88031b4637cc3da821305aa3e7a6c0cd81000135f62d0848b00020f7422391cb089638346728d7d1b03169c8f04d7d88220f0c245854b179a13e42a386090c561844056919c99cb15bc2c086aa979b33945e64d7b94aa117c6094d6b88220f0c315802908fa18226a9c33126e1184676e8eaf092a00fc6ef45618ffa1584406863d21461842672c429085a3aba5e6cdfb1d4d16869138ce50916000434487350a9a065c0cf872f0a960f0c1ee8bcd140635b4591844b0d0a39fc2d3859f080601942d093709a1b167c35543e98c8a0fa42254ce580021a2439a854d032e1cbc2a58679179b0f745918d6d2396157c6b58cfb06621b4c42e87ed22ce34da404c3c30b462022406c0010b46169c2b086119d9e10747574561884210ac74f447b82ca00a221fc1ad087e1432202d29d07610f5e9868584800315842a8854d0a9e152c00084051ac2353423d84d7088a18f46b58b231ada0f5c69b447b800215442a6854b080a35342a78d610c22118e22284470e9a10360d984e6880b00042b08e5d080a10344068445088e1d1c0d6850c881b1014000840d088a0004202840d291e0f14231854b0c7a2f3423d8cc39cfe283422f889e979b153c2a58bcd1ac5103620685611cba0fd41f88eab09323b2c7704bcd8a9e152ca47845f154129d6373850c90df1114223874714e9212e28285070e8e330a202c40d1cba15442a584051aa61a446a8480b82d64962202c561000210342a58551253e2e4c2a58551162a042c6a88c73080910360008463081a15442a6854b09d235144f58d5913da0f743cd923f08f639fa3ffce9f08523b1a3d7c41d083e3a9a3cdc4450ffa135c1f481ad0dd61432377d23f08891bae37586ef0b09125e31e87fc800300042b0879b1dc2125c206846309d247823cdc79b08520fec71e479b8002393a24bc4291d5510362a5854f0ac22c7c2068d6488d70f7c225440d8a9e152c6998735032e1cbc1a18dc6880b1cd40cb819f0e5e398a1ebc735032e1cbc1a186d7179a459a1eac0cb089500062068d931cba118c2b0879b09f2125c20083fb101a10142a8854f081e322c0008ea31b5a3ae4018804d07ae200c3da842b1dba1f04a6b8e25105237fa000ce5d0ac21e6c27c880d08c6125c20083fb07aa00043ff880b08d6124c71e43d59d361ebc6d340018aa2153c1ea83d70ab60004026920d1b45125e40685510a9e3afc76c849707fa3aac2cb8493241a11ac000884a892f3b644068ebf0aa2153c2018db3092e0134235884ba6b60f5a406c3f107ee0fd46d98eab1db21ebe018859724191e6e3d7840d9cba1e6c2068413083202642a6854b09d20f748e58d590a7e35b42258d6b0d2a117c9dd80b91999201604e84188c131d3421e84e68b430c74238c331229a33ea206c4e910de104472e847109f2103424f84931baa063401f85470162032c1ee91eb0172112a206c86f1cba118c2b0879b08e20f1c27c83c30a92152c4f5842b0c12201476c8eeb08d6168440682590f6a381c74982d7081918262a583a91b121824043883f9afa360468a83571b05201623183c30f36152c4f584711cba10ac437859709f2143c2028549107e3b7440285a0907f0f0c3cd84711cba10ac27e846b101a1e3c41f884b0a8e05bc0c68e951bbe00d416c9146909711ac403884b0b2e13e437b8eef1e2e0ad42cb920d080200c401a91eb1b1d20fe72e84630a9627ac35f85970a9245243108d5b0e32117c7718a9b241a47a404080311b31199e007944488e321bc72e84630ac213e441f84970f360f0c2088470892f13041fd8ed9092e376a238c3dd0ac2118c72e85510a9a153c7558ea31d36100433384971b46373402683d70ffe202c23880f11cca077435f84e7007e18aa437c79b231120fe27c84e9107d1afe2dc86bf0b0920fe2a8854b1a8a15842318e5d0e5e35741ee8b1b0abe33dc437910d0a9e3a8c74d846b26b6458a3cdc83f09f2103c3cd85510a9613a46a2479b8a1e39742a8819b032e067c2a58d510d22354c7778b93162a042c950879b0f260524639c3431a4d20fe2fa883f09d2158477583fb1d5e39742a6854b1ab2150424f818d1bbd20fe41f84e90a9a152c2a0860d08be4eec0558c72907f17d42fe854d0a9635ac274853f0f971db438f45618f9615842158e3c8f97118c886856108c63974245842d0f951ebe2a6854f0a9635822b0c7af0ac220fa404c5f50b0915862b0848b257d15862318e5d0ac21f2e02083d107e212cc2518ebd1daa4d049ad846a8ac339742c5846300820f441f883fd0976128c2b0846b10121f2c9a08e591ba200b40ba8e888ac3158475c8dd52682200c3da8dbd1bfd20fe3d784631cba20fc7728d0d19ca20243e593411bed3436245849d07a2010c6ef4ce588c639742358edd0946443241fc7af08c612cc88647af9c7a1ebc72e858b107e124c906846b006220246db87cb26820fdc761483f907e1074767483f8852101476e8ee5299a13e42bc91c729a2377a3d7ce5d0852107472287af0bea) (ReplayFast.packedGroup 6 0x12c2c68d94900733848d886608fff159c2b986b285170e0414547d7849e025ca2f47af8422084c78c479b9232401a3a8c7470ea21cfc77191868e6b3e1c24a90c88b073f842c147338d0a157a0a5c14b03864ae2149c0f105251cbe2fa84188ddf4dfc0db46478afa15bc3144195a6160652308c59b0b1e431a1dec58d077918262ce85510c4116861a0925e8ac32cb419f8d408aa315c42b485e48a9315f42b7862089c715ec2b6862089b3076c88e44ad85320c4a23dc765026e4f549e144718386071c516446b8fce215c4098793068611843b192ff026e4f0c738945525b2162c026912a88c70c9c0f690068887116c63043618ebe0cdc42687e727321f92192c5a5266d0a2e192828b0d761b7ca6a87cf0fae0d8221fc52d037e4aaa1f4d2cf02be063c01f92a884eb0eb43238754832f474c330401d837e4872000c54b0aa2007413a8b93032e00020b4c16908f5067e01c94c6832f153c2a585511a921a2439a8197033e1cbc2748d451aa22c540858c73274109d62a8854b003a15346a683e90a7614e413a80010d5615e433b86792312320a1f4c3e904ea382400043e9800200742a8854d0a963534661816104ea15442a5801d13ba276c2a68d4d00022f343d783e90ae246243ff43e98dd620242854275901a15a400e918883371db4355401d800200740cd82750e7e1cec39e86890e66065c397854b088612e425284b5087e4bec2848ed1179a0f0c20781ab035a168c38a92bb08c60fa42c281d903ba28444e38a1512060c6c45d85350879118e2a592bb0a9e2e8467d8d668887000400e827508861db435585a30b3e1972221c001003a110c38b876e847708ec2754443833600740008ccf08862f342d18715266d110e00e819b1b02333a0cdc01d1006110c2a6854b0a9e358418e873f0e7a0f74274819b16461a1423844439006000434487350a9a065c397854b0da621743f683b51a6d10f63839269294509d62a582750a9a007439e873f000219e42a7823b1ac109d600e873b0e7e000433c827525f63b44284843d035a112c0cb872f0a9e152c1f88bcd0c0a1c541ee8d571ace2e8468d8531186110f6000869d0a9612e495d8e8508523a3a13ac001096a007400087170e66065c397854f0a9610f42a38d671aae1a246b286af1a664b2c13a844310d61fb4a518343163d10fe222843f0ff910f600e80010cf21cfc39e823b87ba066e206844a803b00040cd84d90cf200741ee8462803b0004235823b0a9a152c256800108d612d4208800109b219e42c0857f08d6066c11d8689032e1cbc2a584e30ea618f421e84410c12356c2af81a5028218ac22f8cf716362a6c03e8d5d0662463ca0b8547173600740848cbe89c719d433d85490a9648548b68815107d1366235819b047600042a584d909c612d44f585611cfe1e6c20785850d8616841f445618a9608ec000846b096a27ac26c819b0b4e168c2cf919f1ab6203422f8a9b01960f74201844b00ee01f46b544e3878a0f0c1e086ee89b311ac11d80010a9a152c256c4b51ab111ae2a6854b08d6066c11d84e91ab111ae0cd846b1096135c437446b833611ac0d684410b421d1426c850888d7066c235874707ba112a235c5490002066c25683e9081e0f0c271846b0c221612235c23b0a9611aa271c5490002066c25683e90476152c404846b88d627aa256c6790a1206ac0d78609242911ae0cd854908e614240d581af0c121d5426e844a833708ec000854d0a9e152c6b089fb13f2355c0cd84ad1ace1a7437386a31cfe3324207858508d6152c2a7823b1aae00042568d670a9a35840cd86e7035a5282256c54f0a96138c6b186f7033608ec6ab854d1ac2000422f8aa1019632c442584ad0ac132c611d854b0a9e355c0cd84e31afa358c3058cb10dee27e44fd854d1ac200042a4840f087a52bc5e68d890b4e48542c24d7d8a96153c6b1845f1542032c30586f70a9a3584000948f0896103c3a394af179a3b9425685351da22e82658c54b0a9e191422f8aa107be0f52271c19b0476152c2a78d5713f227ec2a68d61000218f42718cb117424b6c0b08d531afa04840c7863d034e11aa6bec63d09c64b6c37b86ac9aa71bac2c2840f0a1532c62a5854f1962066c67dc5351d1d066e11d854b0a9e355c2a68d610a6e14e46b38ba1033632c61c98d328337000411d854b0a9e355c2a68d610a6e14e45d08d670a1e1a24399819b032e1cbc658870690cf0cac433885727c1330e33b86791da108ee11d9348940705ac379836e888714bc383417f866a05fa11dc4430476200e2a6854b1ad908ee2a5872f033e065c2a68735000208ec06780d308860f7440180cb154e122c00086890e6a15340cb819f0e5e152c5918a0319f62c1469b4a038d12157c33c86850d62453418e834726e201ac60748039406281434485a70b3e100c0328b2326e20cc419e831d068a33ec6668c0f0d8e01fc97044e38b46167c32c44438476110c2d084d9088608ec2d084e3088a103c1e186c30d8e1d140da85490002485406581ad091614246f788030d56161477794ba900700043448735032e067c397854b0b4e167c32c840315620194401845f14f6354c516480399fa354c59344e38e8a138c21f45a1836a06cc2a4875507ba139c281844488871d3411d81b30886139c0008679078a1104065863d0a96)) (q (ReplayFast.packedGroup 6 0x226c381893d23b6224249ec9510eba208c41588410fda24f40e2889107224ebc3de8a06927b254446786dd1b8a1c1a44dc0ab1136117443e489b820e02ac3ae83c1078607148fe88251056215c3f6889b035a057c2238a9909d222441a194a302023b6244dc0ab07820f0c0c781a71122111c2748a990686040444d470392a21d742bf856d004615ec2ba8015078222d449e81c50dba47f441188410e06182c05989451dea113c49a4439891612d421c81211dca14a47c84e6d87820f14736941713ee157c4c74ee5856a371429483bf1f2e24c47a74dc58722224221cc4bd087110fe21f92ab038a22ba21cc75d07820f0c1e28ee51f1a3e2c6e28f8f1f2214b474988af248214140e28151035606b43a286db0e8e139c22688fd087223e2772cee50a2e3db2772c3c3078a202c76588f31dc30e4c4484edd888a231a76cc37b1355226e44d845713ad3b56065844c9d9f18c431989dd13e6256a765c37b1121211e20388468f7b1b743af8706836306c43aa42958b364db2078c0f106ae0a543de91a49d0b057c1b54e659d0a3992763c0b924412a8614b831506261d145504a758b360792500c7450e3d27362e5865a933b26742af8a0092d3113c4b449c987820f0ca4749bf87860f1453a489193920f041e189bf1122523ca2549bf88c2115c4e68ebf137d3b0e1e084449d7f0f041e189c28a2f3a4c28b89109d7b27244f994489aaf355c6a84eb9860e082a75ac9930abe27ea757ceaf14261d9c50d4eaf8ec21d8c5074eab89d21b22753c9e5089e285a28bc517142d3a8e477855f11f9145e28b8a0a9d37413c84d82c71f8535fe1e183c51afd3a5622e845313b93a4e74985210a5a2812749c9050a2a2402747c121098d3a3614b82e693e719241e083c301aa11324f3c1ab034a063a4e1c63d088925460b09240912f14bc28c8a0a86c723ec161816113d2057c4d381ad0ada008c2bd83bf078627b44e189e7112e02ac49b82550a260ddc1b18e9121da2544908862493cf3a3c1e083c3089a18f435942c3858627b2464d1b70dd20b8439042c3858625ac4648e9513ce269c9c491b71312270c7498e8d0ed627ca746d28d0dd215b42bd8e8d0e4927ce34489f324c23a6a4f3c9c3248227a4289876b248227a4370815906aa0e8c161896b11923a540e28ea70a9a279c8fe8821102e1dc491b8ea30e7e02e43918897192a02f405f895112ee2752753c3c1078a04d409b89f093cf1b840ac83a3038a15341e083c50e8a1d1c8fe8821102e48dc7518771026204dc27389e69d470f041e180bb089a101c4ea4e9f81aa443a74ace9513853a6e14482972686262274ad24113d227d428a8e9508ba225a74ac9f50ada15ec05589370c520e4430790ec9d270d0c4f94e8f88ae27524f8c9890abe279a359c45b13e10b0e16189f50d660e344e146b393da15fc15a856d05861acc4fa924113d20efc1e1851521de3a3c74890ec9d1f1d7428a86dd0c0a1c247f1886b05a21fb43f789c285870ad42bf856d0af61ac439282c30dd23554746c72104ce1db431242c3856a15fc01382b1056a15b42bf86b113e6009c00a83c1078a2324095833d031e06e40e682c3057a270c44b89ed069a528c2af846b13cd3a2e0ad8117031d3a267d190af059244225abcc8127262d5a742c3931a35399668d946d2659398e1bd94ee85870b0c16b8d508587398c7a982c31e85398e16082d91fa9397638c87130ea939662d18dfe9cab3e14863849521a1393e33e84869c970a5c1a94e458eda133271ec37b260d2e66289852b0a462e625eec5290a46302a281c503098d0c8e19a832317b938962f885f30ea9384609a833125b13826a3193be9c0f0cf45e841d58ace07526cfc59b1b3d36ce31f8db29c0709dc9488dd69bff315c2c285f7050537ee185937c9bef2e74562810f15ed37ce17183529a8705740e681b70142449a691c5f10bee48825d9cbc5177a2cbc9c98bca9703350c5d98b810726348a5d9c379176537a653392e718f1376e90794671bb50f6e2b483da97ff2ffc22b8c129bbf045c1764ddba2660a022c9d0fb0b263fbc2c48fec94e7334c22e8a729bab483c8994dd1873234426e6c253049e37262ff836e9b1f17dc6c74d2788a6349a6e3ce7b05c936f62298bfc9b6f19a414a4db38eda19826d6cedb016d369e08b80b09b470294333417182e203a408a4d998e7a1d343304d938c3a09a26c7cdd704a2025c14246cd8b361b326c4c63d292d360e06482849b03032c24b4c958bee099c73b432f865e32526bec6c7273d35ae27c86849acb0f741ea4d618bfa13f420c4d5d992625dc20a4d59841646c402c828285fb0bf43d94d57858e0b5c16d8f749aa3354416282d5214d35467c982bf1ef530c6877849f21b929fe37993f4852304d414893428f2f14d4618817b0c0a1e5c53f82689a9b0de4912417b82a60e1c0bd45e78a42179a6a4d4e5229934de25f818e9a374c84a3694df16f115562aa928099f719fc1594cf78ad61882664c5a30c4932c60a186c7229a0c6c0fa835298e7059423b8506979b169c1e84b93a072412c1ab9052964707340c74b1ba6662cb258bc03b29651e861d281350f412c5658b8b2708a22c5258bc44f162d2a860d5836e92331d7c0aa852103e122ee360831906360a6c1a9484b884a44a241fc6ed27c520561648fc8901b) (q (ReplayFast.packedGroup 6 0xefc1e288910eca070c21e84c7020e518221ec1c3067a26742878a1722f21564412879310ae052416c87028817158c31a800b118a10f446c88d3087e4cbc42a8759074e0f041e1854b235622bc20588cf0dba20bc31686371db910f644884ed001618d4462857f0ada1ab41c6843d0cd62432276c00b0c6a23142bf856d0d5a22443af84ec8ac718d42b191131d7a22dc19e895e8ac718d42bf856d00161ab42b188d912be3af43af85648cd7102c5038a130a2a45e22b1c6350afe15b400586ad0eb21a4c335838d0d161ae4080856310ba1fb43f788d28d1715fc2b6857b0aea10f427488ca887b0e343498759077e0f142b184ed03861cc444d843d0816143c26381070a3a39b2335c6931d7a22dc274895b12a6071435c8da48c6b002c45c88910016119c1a189731cde476c28a939312de102c4754565a56a1fac41384ed121a102c5098a070a2a476a276c027077e00541e2816f28320494a14446d8fda0eba21fc57f0ada15ec2ba83c1078a1ae435d88cb0abe22f221cc339068a119a21ac1c52881067629691c882af3afc47c400b8016055c482819d140a102e29c8950833b055c005819d141e241444883c3081636044ee84070156285c2bf856d0af615d41e189410c52183c1c890e48817228475f8e94876f0bb49c7828913264b249a142e989d227ea0cec00b033909c61e083c50d721aec75a419d88a227744e4817b88be22820abc00b142e002c44883930ebe06f429a816f11a6284c1a183b10fd61f943ce884102ae05ec4d84157877e0f0c1e2880b0a86281474892c080170efc1e183c5087210fc005816f02ae09c44058543098e041c0ce8a07296e2242138c157087e002c296875d037e47f4411879911220e4ca1f817b136d07ce1e083c5130e157c4eb419d8a5a1d740df91fd10461e64276889082af10fc00584390a5a1d740df91fd10461e640b783bf07860f140bd88c11016233c2a181552802131a099c9c9118d002e21f875d08720efc1e2800b115e0484263850f0a72233c36e8133089e231a099c8d90a9615fc2b6857b0aea0f041e189f3116e0e9c27489c9119621f435c81c923fa04cc410400b887e10e41df83c50016243409084c70a1e14e4503815709d227fa0abc1c50eba47f441088250f2604dc0ab87370d7a26640ce81d7889e278a0cec1c50a9627cc4e4895f115202f43b88159136e0a5c174831d068e248c96c41578eba47f436e88210a960f041e1844f13c627cc4af83a7026720bc31684448017071421f875d0872152c1df83c107860f1400587910f26203c41291fd0a1e131c090889b1d26202c920850510de23cc0d5874511f24c44273843525fe23f2005c43f08720efc1e083c50016157c49e81330242131c28781c50eba1ef2099c1c50eba0efc1e083c5113623f409b92d902920194075c107098e143c8fe882510ae1b5c2e58402801726140e2875d0a96122c1db83bf07820f1407584c70a1e47f4412882110ae002c40b8e11029a23bc43c81310332067409b81330a72262c4c784e70dba48b427a86b7105e102c13886d30dae16b4236868f0ac903ae0838121029204d4477400b838a1d742a582b5076e0efc1e287d1001609c40f981350d764d0c9bd92df02921b4c0eb80eb0b16086c2d9804b020e00b48a384c70f12143c3db87c90f5247f47588157104218d498841f38eba002c1388813056a122c1df83c511de0484263850f03e603b401681150f121dcc403846d25fe4f0c227885084e319ac34586d283e71d244a2400b8fa2204c0e282b525de002c0a481351289002e0e2875d0a96122c1df83c5020e00b4263850f23fa208441581f301d204543c487c9001627dc0ac894502af1aec9a18db70da5002e1db83c3078a202c29c88f310ee23bc0ab800b25bd07ce40b850f005a122c1e183c509ea27dc405853911e6226c47793110dae4d0c3d092df04e216b40758047043607cc08a878d0f7127de27489f6887f237450f81c50ec610fc28787bda3fa20ac3f684f1112110fe46e8a1f038a10e41df83c5098e041c09089110f7a208c3cc8dc5087e05da4cec3c1078a04dc09a899c9b8b05440aa9241141510fe295891088731a2421c88dd143e07143b1843f096a25445058dc50a2647f26e2c82510ae24f4381443f8872287c46e8689122212d421f88908f7b1d8c0e2852b23f91c0e3b183c1078a1c0a21fc763038a0f041e28343087e1c0e3698e710a2f1aec4ce443f90b6217441387ed119a0ec4a1b8379137510e63448439096a145c75e81cb0e0610fc457889b0686369221fc3c3078a0e4c9c9852d087e0d0c36d86dd0a0a233a381c3c3078a24341c9852d087e1b6c36e8505140d145e21c84b50eba1a241e183c50e06141428b8891157a476c41288231056215c42087ed1b8a243450383930f7937166e288af11360d0c3694dc587263be43de8343119d2516274898a8e071a2436d87032482145c21f89451dc222ba4a2c6890db610fc3ae81c523fa209442b8ee1121a226c369893d8686224244dc3c1078a1ae435d8ea28e071d1c36d87450eba152c1e083c3078a05440d581ad09ce1134381852d115e243447388fd11f207141d381370d720232381c3c10e8a0f140d584e70db61a2421f889123b60e4c41288af121a23f442b83431ce1023631b808c887310e434484b50a52) (ReplayFast.packedGroup 6 0xcac831905b09264152276c157078a0f0c405800b0a7d055e1e283c310160074005857f0ada055c355889709a5055e1df801d001615b42bd83c509da055c1e094270c4a099c0f791d482af0f141e1880b02ad13b61e283c3101613b21d1c3b7074513b60ab84d3877e0f1484d9091092641e21dbc4c9076d102e1df83c3078a41dc844842521250f061df83c32132212c84543a3878a0f041d1855f08b627ea1d1c45b13250d8e348860b21410b0e1e083c51356157c4c04271a1ba124c874417b8e8a1c820abc5230a32281200ec00b13da002c359800b0176269c00e89f50dd20f141e1880b0afe15b43b6889102ae187481587230d121ac42a0850f02661d9400580bb134e1ba40bd93f713da26248ed832b158d064605c865e82af04cc448876500160f141e180bb134e202c4f4893702ae03ac47d4157801624dc448801d13ea0f141e180bb134e202c4f480230af6057c94682c304a6143c4f989ed13aa101c00580bb134e04cc1e190691ba60e24195896b27122622075c1550a3e0e3c0f8401d801602ec4d381330eb20f141e1880b13d2147437b89ed0a7e0d8c0aa8ee1003902ee0ab800b026602ec3ac89ed0a5203ac215827081d703ac005857f0ada1aac05d81330eb2055c0c889ed0a520efc1e183a30dfa108486d43a393da09c644881f39c7a48248ed419183220efc76590e083230f0c20e8ecb21cd055e09980bb0a5e0644448815704e21d640ab93c110ce264a0c8c3c1078a157c1db41578dbe072c73140bf8a1e254444b40bb81d6285c07580bb122202fc099840b001627d41d183c10786152c3b181f3141614440ab8821105e18b40c8844513c906462888157032220820f9c0eb03e6113c4f241f381d602ec48883c3078a320c3a38ec282af15640e288dc817f0f0c1e286db0dc2320c50540bb81760e1c36f80eb02de002c0ab8545086e15fc2b686ab026602fc05d838702661d640a9800b13da06fc78540bf8eb20efc1e28691220e43e43838495297a21a205dc0eb0016055c21b83a30266102c5058a170ec602ec90088210c5a205c7d389e5017e07ca21bc5350a6227d20abc16f01d6002c2a3815724821d1421b443d9d22439486f842321d910de1e081ab078a139c1dbc00b09d507ce011801502de02c2075c3b701d635fc28789bf02a207cc09943b781d626fc1e28eef120a06b41e083c3089e111c47c43b19d2a2284227889487430efc1e183c521e2440c24a8f9c82f704cc00583c1078a05ea0f9c8910eca0de40f840eb81d607cc50283a108ba22721d0c3c11dea113c4ec41f381d60e84448851323b6208440b8fa71d7e1b842a6876d074604cc00589d5102207cc35d83b1065618748bc837712690e86075889102661d9400589ed0a320d542bf856d004615ec2ba8ebf13ba3e9c1d0881d0c6e1fb44ad915b12820954327921b11410ec63b191db104a208442b882f271a18b44e642fb83821e820bdc6b90d7627c2075c0eb02f6283c174c45d114905ee22d817a81d727241748eaf05f603ac1d0c44f074604cc00582711d5a27b217dc631089e283a174c9dd08b627820ebc40101c904ce0eb81331425075e509845d1151055e1e183c50a1a321c282400b8016284c0ab800b03ae278c45484611d7e286a0ebc00b02ae22a422b8a1282af002c509800b02670f041e1948f03ad002e274800b02ae27f422d813282af04cc0058ebf089e275a099c00b05d102fe1e083c31da9002e005813281771d8c466400b89da002c28b83bf078a04dc1d886a7017e24040dd80bb0f2220840ab84c7020e158a0abc5170a1e156450240bb8016145c27680bf120206ec1d881370a9e1f3c40780bb02ae27644f98957074e1dc40a88153135a4e248db898f05120cc417d41578a2e03ae2278a0481774bfc0058517017e02ec1e083c3086e111c4ec40bf817e24f444881370eca070c92e40bf817e1e4c3f3893d11221d945af40bf817e002c1d8813709da03ac448843d0d4e1d941a18e99020e228403583b7123d03ae05f800b07621a9c09b84ed0d720efc1e280b9127a22441d0876503863a6408384c70a1e27244ee80eb02ae283c7678819136249149ef4157804600548ad80b681d7256c26983b4817f002c1d886a7026e13b435c83bf07820f143b181c5017e27240ab84ef127a03ac0a444ef80ca020443192d882af07143b181370a9e1e443c9880f104a4bbc97f8559119a13bc2b288f9086e1e0a05fc3b109da002c05f81070c6a055c43f4635838a1d8c09b88cd104a1e4c2b1c93d029102fe0e287630d4e04dc2a783bf078a131c2878559104a204c97f80bf0ac60f041e180bb086e111c22e8894817f20943e8882110fe159431a8771017e02f447c89f311cd18d60a8815911e646dc9c48289268623ba2b2c3a1074e3af4473456395f20e8444845178a6e35fa1d8c3b10a2d13b61d8800b09da145e4b9851708ba222228bc97307820f0ca47896889db14f41df83c50d4e3a3a1d8c3b10267234c22e844f026621f21d8c137067a1ae400588910eca070c6fa83b1256e10fe19e879310ae052416c86d28763070c3b2833d077e0f141d88dfd0fce1fac0838857104e1b4c34484c70a1e14f48ed890482af118422b8157121110f60dd81c110fd102e1e083c50d72145a005c40b001625f450f88dd067a26742bf856d0d5a)))) (q (q (ReplayFast.packedGroup 6 0x7644cf8eed06b207c417a80df00ca178c11842f583ba0b942b682e681bf136405e83a7068e230c4c181c105ea1e1406f43a383ba07640ed900106ae4012190ccff138e071446140078d1624ba002c005000e24bc4a48913125a24fc3af837b0a96072c96987eb0fc613641d381dd03b2076c804903b209a07b4137826d06ba24ac98881a101171adca1d4007800a001c190808b142a0dec4d7408b86423bb405583a306f6022a190c3b31dd9001e003832111ea0ece4e380ab08ba223a190c0070642243c1d7ca1501560e8e22e88aa8643001c26c81d90ebe0e8c3f587e50f0e210419083af076602ac294889f017a071c06f900904263ee21d9c52912050ebe294891c87470ecc9698afe86431d7c003800503b60c84949870886ab048417643218dbe06764d788f1011702ac22e888c800f00140b78eed000e022c0a9899f033a26ba045c00502de3bb4003808b0fd63bfc4e3852d0641022e3ce800502de3bb4003808b064344944e3408b8f3a022c89289ae811714d404542b787ea0f520f8c1db0ac9022e3af93c6800f00140b78eed1372001c0a989d3142a1dac0f840078a562852002c1dd03b6075c1b6836b0e161b6c0a8815f000a274c492899b1412243c19380070116147c27b408b903a1fb48bb8a14800f0014492870b133607740ed836b02be243c1aa84d903da274c0ee81d903b6118c8048fa9200240141c591a50bde022c15b800712f500160ee81db06d6057c385835509b2076419083a3075e07b426088f5071a23a400284631f52400480291a50bde022c15b80078f7e1eec7aa87cd0f560b8c0039016800b002c1c684d903ae07b42c0856f0afa07642bb851507ae075c1aa858103ba00940ec81db20623ebc80190190e021bf42ca85eb205e40cc00284a9205914569a3900e800f001c41444c189b207740ed836b02be0c841d1870b075e07b40eb8393138a14840eb81d9051b150c80840058ce6001414643af93060e4c47643a3922e0e4c46f432189b20e8c19081ed075e244a1d1c1dd03b60dac0af870b03ae260c4c6891911d90c860ec81dd03b60dac0af870b03ae1c341d783a3056a0c841a4901a875f07740ed836b02be075c48b891b11be1d7c0de85e68747075c0ee81db06da1b6c1b5815f03b205442b7872911ea23a447f875f064e0ebc3f587e50fc2210428a902507461c249168689084a0bb426090208a2b1454481472983b2076c0ee836b02be075c29a854320491c36497893b1232238a385c1dd03b2076c1b6836b0e8a4e12383c4bd19c91c0e6be89908d67084c78d457f8d4e1c9226cc57f0e061cac35984d908ae1b8445144d989b207640ed915713bd1c0e2bf86e1141a1cac35942f786be0bd417b91cc8dc307640ed91568d6715fc26c86e10d66227a370c57f09b2118422c89da8dbb220c230893e8daf240c1bc89ae8d671154449468b86f624b2335c66b11c60de4496466b86ee0e3c478464f92ca25ec1bd89628c6f1b7c28e8407246d136606a864909b115fe2bf892703b609742bf856f0afa18942bf863711ca191ca4c8c9112b2113c4a746378afe05bc739457f929a18dc47281bd0afe25843af83930bce25540eb8797129515fe2bd857e8bcf076c13486050bcd14b63cf852c8c870fdc77a46378156221422e89588c6b1b7c936463183ba076c742457f92ba116c4ac457b83b6364a2bac1d9201115b60908ce48acb1524134456385923f32296c1bf0a5a20ac00a41d782d6075a28bc643050d13be38687290e1513b60dd91651eed138e151837289a7002c053815c88d34adc21bc6bb026a1e4c3e8885702924d0c369810725d5102e3249466878b166c7df42298b7a08a48df43c386de0dac2ff92d4878306341dfc09524910ede2cd858d1f890ec60d381ad031d0e8e3af8dbb075d0e8683a8363a116107483c42e9870e32ca0ebc1dd03b61bcc1b941578a1a141c3738546826704cc1c6838b173d04ce662839316c903c66028b3917e24e4c60540bf8b3a188205dc1c328663a62013c5970795008e29481f2803b1ebc3cd40158eba47f2005c00b003a005405f857f0ada1aac0788ebf017604cc1df83c3078a009c405853f1d4e0ba4348841d21f100560788ebf0176002c011857b07860f143b68015004e202c2a0928d07620734055825323f603240eb40279362113c4d14015877e0d8c078876d1d7e02ec0058e9502ae113c4d18895002a107421090f70c3a4f7c0af81cd07d22324591401581e23afc0ab844f0176268c1b1801d0016009c2b680150741055e0788ebf1afe0d8c00e80bb0016009c2b680151362055c1d0c3a105d207bc967812686c7007428785230a3235fc50242e9877e0f0c1e290f12206124c88242c38d760cac3694157940a101c4ee40f181e2283c078844f13c2272417440bf886e14bc05f891081e3007405d800b0afe15b42bd83bf07860f140ab8363058635fc4d685190782134ca13908b2122189464a86b103de11a412c906b20860ad4078904e86c7055c00e80bb0266002c2bf856d0d56138c1b189ba8587143c0ab80bb02660edc44889b105860cac6e94157803a04cc005856d077e0f0c1e2880b0746055c27684ef0e36102c2a092cf11223b7c0f7832b20aa4164212873489df13b40ab82f1078a0f0c405801d0266002c2bf83bf164a15049678891223e) (ReplayFast.packedGroup 6 0xed43f581a1026a04dc4958d7d127107c60a881d706ea0ddc0ce81c7000a037c3b680070b02077401281d903e246147ac8eef0c3a1a2449486a7128e46d422e8b050e0507c60be893a83af067422e89c6833b054400280df03b6223c1bb8d93110505460ee81db000a47544da81dd03b600148ea88bf03ba076c00291d502a21d944cf415183ae07740ed800523aa22340a8819d12fd075e0ee81db000a47541a1899e833b07740ed800523aa07646be89a90d7204dc0e08007033a258c4cf8e75289a1a241aa89a4833b07040ee81db000a475421f87e7076a267a0a8c1dd03b600148ea888d03820cc44cf83b50fce4cec21b896281bf07740ed800523aa037c446814b936611844d740df82a2037c1ba8971110e11844ba40df82a2001c002814b04e6037a0a9c6a709d5037e06f81528297037c0a5815382a6220422f892082a7006c0ec801301063cf20a5c76503ba07640a5815310f6070c1a191670fce215c21b888b1afa0d1c44c93d305cd054e22f814b941a1dac0ee81d911aa054c11982e500ca041c50c83430295054e46a81cb0ed60c741a3917714320a344ca40df8b9613640ee81db0642037c173831d02a206743198152833b0774173831d000e0bb40908a0d246627ba06fc1510d120c842e580de82a72124302825f04d21b7206fc0df24320d0c468887b08c223520a8c9c7111e11844e540df9422229c2308a18800f39cc0ed8005000e364c06f4007800e271a06fcb2b000f001c0ee81db000a475436b8151033a07740ed800523aa001c36b815106f2037a0a8c17d1ce5001e73981db000a075c0a980071b26116c4ca40079ce6054c0a88575000e39cc0a982fb05221364136826f0a9600141d381db06ba0bdc6c981f085f7072c0df88f483e31dac3b389ca82a7075c739800703ba076c00291d509b20e9c0ec89af120626440a9829102fa271c50681bd0ed218cc000900904da0bda0ebce73000e07740ed800523aa13640eb89c7135e240c0be8a0d0c661da46a687ed03ba07646be89f90a9e076c00291d5135e13641d38a110d721ce41af829083af39cc0be8b2b239214ac0ce417d8af60012045c54b09b20e9c0ee81d90ed64b4c3f587e30342022c417408d9656271a003c17d03b6001c4e3890306f240ea003c17d000a076c00382690c3a2cac0468379033b116c483408d83b640ea003c08d03ba076c00291d5000e24ba0bec08d03ba076c00291d5125a26bc0a8c1dd03b600148ea82690c3a037e22d89b2811b07740ed800523aa037c046899e81bf076c06f83832075037e12c81dd03b600148ea800711e9023612c81dd03b600148ea80078cd640ea002c00504b2076c323825c800b07740ed80df011a2524002800707260dac0af88e2800b0544046894901be00142c0856f0afa15dc0be88b5068e24ac4a3831d0ebe070c146884c82fb02342c0856f12521ab40eb907082a30234459894901be07744a3817d068624a482982e505ce0e4c672812111c5023606f8005011a05446d0417d8b0207742b782b5281905462f181f0811b0094009808d02a225ec1d7890f0716049417a88da82a302340a8863102fa0e34327417d82a202ac3af808d063a076c134860502fa075c0ce86df0e0a11b4435419d8c6205bc0ce41d783ba42920bec88708ba25c20a8c75f011a0c740a8817d037a179c17d896d03ae1e5c4b142fb83b609a40ee90a50ebe181489a417d811a054447485810ade1ab41ac890a82a30e341c988e8811b0c740ed826909b20e9c0ee834702fa0e8c3af839305f60ecc77688ad121623b40eb836d06d604d435d934711fe1b6c0a8854d011a0d6c47b43b387460e4c17d837b0ebe18c445f897f08d226d21d1c99b11b628740e1876508d10d6ea5d8d810a9105f60be899b11b628740e1876529460a3621b87e682fb076c13486050ebe05f417d884d0fce1f941ad88410e0a0a34384435b83ba076c36d86df06da22fc4bf843713690a360be828d05f7071c0e1887b015622b2146c1dd0d120bb40be82fb11da265c348828c85f721343f3879303ba1a24176810705f64bcc46b42fb909a1f9c3c981dd0d120bb40838691051a4bcc456428d824214a44f5417d83b609a43028f2d0fd61f943ce88410a6a07740be84ef020e4ba206fc00513a624bc06f828d133e075c31889c511ea230c4e781bb0eb2179a17ac1091ec50a364e9828d0eb2273a146c9d3051a271428e82f5130605642a681db04d21814960886b05f623d42f381bb11850bee26c80ab111e02f417d88c285eb07741ad834705ca1c1c173428d851a0bd41adc96513a616042b789cf0d5a0d66349907085eb07740ec89831afa0d1ca21831305ca0b9c3a281ab19ca12c4261850885230774826428d939e230c14681c10376223c05588f4851b274c3ac828d111e02ac3cb88f4851b274c06c828d051625943ac86df03b609a430281dd10d21c14344869105da270409094ba851b07044139441138d037e49789d3000a076406f83a3133e075c31889c511ea148414640df83b609a44e980df111e02ac2a48eed11ea075c29a9347138a36044de84070a86422a06fc9d309b20e9c0ee80bd01be0d644cf8eed07020d5c1ad89651c5e0bd41a388c3139e260c0e0829086b303641ac40df81b2037c1acc6312975037e0ed8fb303ba40dc15f89651c2a)) (q (ReplayFast.packedGroup 6 0xae615c82cba0a60b547b042b985960ae482648b582ce058c01448b390e24b32458cb01211e107483e413b82760412457c38f196522b66d586848ac7355c2b18f469157092c0b39273050522a62d287668c83017402c81b6895706b48c891190c82112a241c4ab0905154e2a9883a914f0d940db48a5893e1b32221c4510885228e1648e6a9037127c40d91a1004d228600f812a913f00ec446448f913e123c7d084991f29123e246848f1f31227e7a88fa4913b1ba4390489b81aa472a44cc76326f644f47084897813606da36ac5cd068a1b5244ac2db26e918c61a386309127105c20a85fd0a110f6613c947a865b3424196405f87b2017a448c3d9251d1ede1ec87b68bab0f642ea45bf87b216fa447c3d9292122361ec92fc91170f64701488987b23822443c3d91c4922161ec8e4e91070f6472e488187b237ea3a8c3d90ea11bbe1ec86ee8faf0f643eb487f87b233ea13ac3d904e921f61ec947e90f70f64a31467d87b219f243cc3d9242921de1ec911090e30f6475b486f87b23b8a435c3d91b1919fe1ec867e90d30f64951457587b215d207ec3d901f915361ec854c90cf0f6493f427d87b209f2429c3d910a521961ec886489df0f64277486387b246f2260c3d9098121761ec914890a30f648b8484b87b2446a3aac3d90ea906de1ec81b6880b3aec78f41bd837a0de420291d68aef02542bb8cde908f390c972446f868611ba414cbb5243d1d062308bfc8aa700dc3fb92e487b3154c1ec8e510e82107471f4777838a1ae43bb481d8ad6179240cc02f24f9205651883411451204622b8bee901f12dc2754807801a336218fcacd063e2b3a3dcc03b1bc1049601d81248d371664163869a8aaf1ee46a245258a4a144463b45538aa6155c6f847ef8af215ac31243d987b2107c72347eb8b4a18923f0cc170d263052281c00d0d310fe606583f9089513f627e85028f9b0cf4a7541d78386022c53c813503d6172c8c681d68f931db495742199cfa08623dfc37b22f11ef600791c48f73115c22c8d5a8f6f00e494747afa3f24edc104468b8eda1874345865e895f12bc6e547a18b3e399a3cfc5290a3a3332290cd7d0699055629081548f3b3dcc7af82c71e81017e02f8ec48f3705ac53f448582d61bcc97d848506dd1e5e04f860104a51e469a384190bfa1c8a3c4c7030e45158e2b18fe88f0f034c014460f8ebe183c1c8938089eb02b405284a882ab055427a8d871e591e1622c93608ee3024c7344577812a01040598ee90b4a17d43148c910c49018e2bb85bd0b76018c01445d5868e4bf22e9c6e70e3d170e04894588ab717542ad85d28b7f16fc2e1400b80164b723b3c00b1bfd1d460058d428e93002c72c47398016516a39bc00b29f91ca60058b16833f002c0cf47278016354a375c00b0dd51afe00586be82d3002c0b441978016065a386c00b22811c2e00593dc8e13002c8c7415d801605722efc00b0bbd19be005866e8e0f002c92d470380164f5a378c00b24a11b76005942a8daf002ca1646b580162b7a348c00b157d1a2e00594c48ce7002c94c466b80164d92327c00b28ed18c60058ec08c57002ca3745ef801639fa2f5c00b1d99179e0058ec88b0b002c5b6458180164be22bdc00b22a115d600591748adb002c62b456580161bc22a7c00b227d153600592b08a97002c927452d801621c228ac00b23c913de00591d289df002c88544e3801622c2260c00b0e4d12c6005918a895b002c89344a9801618aa238c00b0d6900a6005802888db002c2c24469a266357480f8ed688c720547da443f82a20fba203cd7d06a108660378e05043237b21ebc7470cc106c60d781b083e71d7c0f942fb837e0bea1dec1c707690ee628e884687671d7c71e43af8ea61d42146c76505190e9e049948484db1604136419d8b0206721d2c16309c50e8e01b8a7486bf3a846f3435d8b360ef21adc58f1c55072e0e5847086b304ec2564355801609ac26c91dc864333aca3e4179870e05e217dc75d19490bde01b83b885234f9c1ea428d868637d20bfc1c302fd09be1a1934c84db1b044b3425f8c8a4f3a0f8c39927d9075e1a18fce83930e948a1419d8d822c0a0bec531205105661108f10829706ec8b740df86ea537a05ec5c11eb5023606994b881170ca455540218eca4e3200ec97726cd001e00e8fa91f6e085c77e400589b2076c04680bd2506022c00380050042324406f893f08ba220a06fc0050af6022a010c08b000a076c6c98005000e15f40108417253e0234499893b080e41a2045c0df0116001c055894308b624fa06fc1db0116001c055856f0afa05f2045c08b1146116c44f408b811607240e389c681170764046900903b640ec1488e350116037c3b38769138d037e4e5876b1419022e26c826d017a0d7c137835d011a0e9c17b845f139626540458a0c817b02f4a4c81db04d207740ed800523aa02f4446861d029502f60ee81db000a475406f81dd03b600148ea819d000d023600381dd03b600148ea80bd02b202341bb80df033b32440ce408d817a001c002808d138e324422789bc833b26bc22789a082b3001c0028159127e02f422d844f12863244499417d8c4a09720acc0bd0156001a0a8c0cb0ff9037e4d9845b135d02f606f8151033a075c1bb81f10a9a05640be81c709b202f41d381dd03b222cc4a387650686) (q (ReplayFast.packedGroup 6 0x267c32e46598eda19643a38f0e935300b43be49a78632392c18d49a18b1e00bc4d049a5895a0d423bec21b0ef9268e2b385730d55268611092f6933f0fd477a83fb116244cc12e4293989a0a4a27fd29b0f5d079e04a84ff082905c60b881e716f20e145c8499b809a012c8114995800a00a2474c3ab08da24bc33f940a91b317fc3aa48a59f622c3a3e2d0531f6e0984830432f87560cba3c7cacb159e0cdc56b478d97b22b6419e8c1c865f050c453914c865b0cb42338341065d1e0e7dc906d1e3608844ca470d8b721b22131c09b04aa094c0b1863f0e19079e1bb83911709068620183a107de135c27494ec82e30e3c1cd83831a2104560fe898a8227494c6c081cd242d011e04080d904b2178c91e899b008e23bc95f87c1208a0fc4024c4b3094612e425d80491dfa3d047e48fc311b23f02024c25b1e2a412481f82d702b1011e2f183d700020204959899b247a08c446680d90c9a096420183d311d2494c8ca863d1b0235940dc81cd0eda17d42759217131a18a4245802b007e161c2d1804724360dc446b82ed115e346a023c605046207ac10782390f8207d40898de51f8a3bf47dd82631e82365443687c50092011c3fc81a10f1e05c2089c6cd03ce229471c907b1eca1ecc3d6915d0f1a1dd40048049008e044c0b8855b022a1e0c1c7893a91d302042f1840307ae4acc4cd923d0462233412c8e19235a13a426b88e924360dc49a88347133e31147dd8fc1092612347e493251f85267e12d899da082107481e48e98102178c2018231235a135c27483d72566266c91e88cd192a1f041b781f5253636cc166829f223e0b7c59288e8914b3ca478e8ef305ae22924cdc5e301020364326820f132a0fc4107923d1f720964832899724a6465431e8d811aca52d40e6876d0bea13ac05b8629091600fc2d186cd13333d8c16d9070932f419470c841d20d126567dc906d1e36419c2c7802f25ed04b612c8fb920123c6c832804b0b360f146ca82b5091610a420e906b20d24c9409680950bea3b9c59248cd8102507a43bd2b303d601bc0e6929b10ed222e44588cc915f0e6c45749939c26096c6f3499190f219fc176498f9f6e096c81c498d87120e541cb8b909317184c30c84b112a906463b6819093131db430c8196930f2c3c69e92ff1a65261618b89810e7a1d3489149838b2a3c22238c0e308e12606497831692ff167431446638366198c142497da58644da4bdc92f063525d6a11854292e721bc8c3497180ee491a36fcbe90dbe305a238c0e1109611c2087cb5b1572043c575496f8b2e166c5c68ffe92db167c43c86ac926724cc7c148778b7a21da428c8870c49170e01f85c28ddb2144376496b823600a24b3c74512cd1c2605086470e1125a607e848892cf180c4974965a672131a4b1c6f3269d196e3b6865a8c47168c1ed862292c321ec05b4923802e248a4afc76d017219821ebc73b07ad25765ce8df71639256e00f80d692b313a41f749578b56069c9de857110ed2556497875492a70eb4140828300b225224a8c5470a861284405494f83a64fea26cc26b09b20eb43aa8285125e171410548119022293a4a6cd3f089e34b24a5cb4117f22b6460e943f182d2526431820a928f073c1a88305036d251624d848e9287123c24f8be092830414014493f8be61bb6376846c8d871554361846c927b15e412a491999d2246469e493b90261f4497f8ce6927313a400e8402926f0eb42df9198926b2a4c22a8a9a926724cc24d849d219524ce862849f21b124be36286c108d924ae22d892a925b17f43aa492b88ba2a5a03dc07b016d24a626384ea924f363c14049258bee11b2491c01f0289248622d8a70923f2ad455681f11489246e691862892330cc45874917835206d40724911812e035a335c0050cd60dc2487c6290dc611b2486c1170b01242e859841d2169242639087450b9212c2483c4df0805241636488829207100c26b84ea9203024c6e648ff8d92221a47ec0050eda1c0c38f48fb8b8a3ae236bc0050eda1b5c32d48f983d601bc33f830d110e11b247bc5430a8e1bac9d648f589d2135c0ab854091e7069c0c748ef808218fc76d88ee91e3062c0c281b691db001406488ed0ecd23be059929b016d23a64748391071e2e7a476c63f24364acc4338c9491b7236c69187ea91d703241d680a702be4b3c434854f0c8212a446148e99a620e6c5c44575812615d405748e789ae46b2445c63f1db600e438683ad000a32544458163095a03ec114836f0e761982470c8e106a523968d4838f07222d02471c29d0051214e8f6924a890b05ac8bf84848aeb024c429818700ba15d2076c0ed28e9237e730800922b90aa6154846c91bb1c5443c48db808202ca469c00511a523662c58175805a05d246bc2ff26a11df602585b30ef9233e32a88ce91ab1bb41b748cd8072015496a80930ae2233412748d38aca0dc2468c87b0165233e00285d90b3a195c433846c919b0014014820d02c60a8c1e148bf81ee00a2380c6fb0e0241c2231c8bf08c50436466810d144a043c510410d8216043451c48cd945629bc0848a4085a70b3c1698fc8849b0a8c12680289197231418c48c982d21422463c6eb0a09231639e874d0cbd230e07d814491834ccc9cb8b1a865334ac1948cf2917f0b6c6a848bd8cfe0aba45cc6eb0a1522de16a82d71ee5) (ReplayFast.packedGroup 6 0x83c3d786028c8719e417646038c7618e43a6820f063622ec0ee8f3d09ff1774236424b8802092a1e2c4a1096e04ea193c29906a5098e05080a7005104b613183fb0c864ed413185d70bba0c9c959814b025a486c4588ced278a46e2096c643276a231413185d70bba0c9ca02814b07564acc459820f0b96011c06c820911760c6418d89a706a6001498f82b5053211b430180950052029c27f812d09d2151c1e244ff89fe4aec295852916b113fe216906e825b1d7409684ff1ba64aea321c26307f6098c2eb8327280a052c1d592b311661774314820f0c8608242fa86470f1a23dc1d0478d8296098c32b83ab0c52221c36384eb0c8e386c023875d064e501495988b3041e0284053802902322c8c3c694948c87167448d44ffa0ca0d8e215906e864f100413142d3984a30b2131c24b02960eac107865d2566501479e8263080623bc26688b30411098e107824b0cba3cf4023875d25c6052c17f92b307ae3de490d8edb06de375a125c65d099a00141eb865d0296083c03e82d3246a486c691826304963252169c65d0c86476403e80771b320f5c0a583ab064e038c0708e190f82275c4e6801f012221ec70d920302860ff447b89bd05a50c9e107884506a619748ec807d00ee36641eb814b075615ac2d185a501c6038470c87c12406275c4e6896103a602440a1830105da4f344de84b705a70d8c79a8ba9257507b688b905305a63d8a0a5c14b041e21640f6804715c230d41a88c5d0b96011c7db8c591132084c7cd414b83da083c0238ae1186a0d4462e8803108a317c0f5887725be2d243e98827029631620f6c1ed041e0d4402383271006083c2eb8401292a13fc4d548038eda083c6d98803108907b60f68047041e0d441938dd313da3bd44cb49ed841e44841fa884483db27b402389b903d927b61078351008e0c9c43b884513d71004a4a4877839a25c410288770cba13340e6921b01924764a468ff510d2375a43bc22910ed0c9e19f832715b907b60238ae518f630ec04581eb03da476460f49e9985a0dd462449e590f24c9a4f1cf79080527861c98b428f971ba43e549c5889e31924ddc44f15c526e69d38c7c933f2d3c1c98c70933b045c08e802893371d943af8c80932f113c2948c669327073409084d284470e341c58b58843f264c10f8fe5043a3cea10fc21f04463c0a4c9d0b91fae0884797488b897612e47894217984630cc9c98b42842301bc445821704223642476c6c709d5222e0378d9d042637b23aec75d18ba0cfc573475d86820d145704023978a2ef45dd875d00451dde98983f70b911c260f582070a4b01bc43143ff98b22d4c63d89c5189106866be8f790abd05c65a8852518d904b662c8c5518ba1ddc57040499a0e0e0c5c4404787fe267c024876d000a011c48b812d0e1219542eb817113161f040d04709825a09641ff9405133e012448b92b3116618643b68005008e47ec0cb89bb0f8222ec0d0412d87fe245c4cf80490eda0014023825901b23ee478d87090caa175c0b8812d0a2a1ebc43c867f2012266c83882130b3242948ae470987fe01243b680470c9a03648fd89e320d90ffe44580490eda00144cf804707fe264c38486550bae262c0d0470987fa01244cf888b07fe1db4330863d1c3223921ffc88b01c6267c4f0865507fe0fe44cb41718cae16748ec85bd11d901264cf804902e2195c2ce82590bae23b43e087090c5217d41fd88e5933a096ca278fba8f1b0d4c181810505da12843554709933e01242ce81710cae175c476804701b204b477a8e1920d210741fd9064825b3c6c7dc83f31ef204b41099008834321641a8898e82e30124445899f07fe038407180390caa195c2ce80770bae0fe470c94691326001412c8e1b0c5217cc443920302e21c243a886c8809326e4002899f008e09641eb92b3009217dc3e08e770192476494d88ef06de100c89085c7232e386c14b87490342101447241a19f724194829878d20e101264dc8917280a4acc1eb899f008e096432680d9243641141b889e302e207340538871099a48ec70c81a10806169402483d083430f5c1f881a093c73ee478d87830b1e00bc7bc877d201126e64dc888b81c6267c12c87c1111647624dcc077243626ec4f080771b320f5c07080e3007200144cf89e313ae0ff41fb8ef51c3226e24f1c259240605c24f0d045243601dc4dd8fb90b1e267c32690091e6a16cc2e788370ee60fdc77a90671c323774834454f854a0d22125c36f0496153a219c43320d1277e7f18f39044243aa4eec98d16c60e445b749db8a2614ac59d44d3800a134c0c749d987062d8a4ebc0a1014e27324eacb3117a22b2c233894b296e2f5221cc5290871274e2d186aa939f0ddc1c78b6089fb13f49a348bd86e2058c45e836c939b0eac2568029036e03fc18d480582d220124e5c3df1de927265f7844f17e5271e5f98c1517d22cf44e2c76527fd2706607851f1679101620292e29377267c023825925da1ebc7228660887314d459e433b887226ec199833b162526ee4dd8466937f113c60049bd8a16143425091b48f1b0b4423389bb0f1a4ee46c249bb868a0d045784481890204ba4dcc04710b20d444d749b7883a41621e2d0791e463f0c1e29010936b45747dd49b3875206da4d8d19b1e3926be82c89ad883a41524d5d2cd28d50cb6684832c933f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a563c180210156005420286948f07008405580150cba099c90d9313108a1a56195885920a51a3e227938720aa10a46e9432b8d2a1a3a17acbe317b60cac5f540158042005430e923d05e91b0e3618783195a0dfc68547839d0e0e2c65046c397163a1c5bf42f5802a0bd40104695a7060e4c1bc8bec8d1f2d049cd8b34802b005491e83508c6f14c429a8d5e85172f7c60b8bd5182a0a2c5f440158fb600522b2d2b306e100561eb83510042099c90d80ab002a193406c808104624acc9a8837125761e0a2b1c12d12a249e22aacc1715a630145f9853316790ee647b83b9036114566af8d1506f634ba280c75f1b86213221ac5d30a810ffe3758686858702144c8401586a200849538351002a48f2154c24905520dba00ac8770042099c30a83512566005446783d706e1005643b802101562af41a68351063a005203ec96505d90056959802104ce486c30280ab0bc608c41eb81eb26a23bd42018e19257e12ec25c812d05da142c1448ba900fa476c00a894c80fb2ea403e8821102e20943e882c305f2113c671407d9046210441287d122f22e0c17c844f00fa33d21dcc5010a850ba61748c9a81bf037c6e843b3a26609a21b9c671107e46e2197d2d122f10bd6002868b06950b0e6878d391a55085e2878ba918e64b420c8cf232022084c7e1417197c2250c879848e825b4e742a1407d87664e4c5b840478a5214ac5c84023871a2f2a010c12d008e05c401085e31e1900860b885e3025a011c0108bb915922f240118bbd0386244c0b885cb00fa06445db8fb724321a541fd8d9f20a90086023812d15922f240118bbd038605c42e58135004229e442d88550f2a1f3c0a49343020e0a2416082e5176d07c69d58ae7282a31720b8c02327d201f4023812d0eda2262098c6190eda1454258855480fb04c48ec812d008e01f40ca81f51e1901f609891d90192486c011812d008e01f42e581f103ea2ef45648bcb17922f145d98529039a1efc3fa8bbb0d7205c20f8c13100fa47641148131025a011c2f1929b176505c61978bc080fb04c48ec80c90e560eb409680470cba386c26688a902e207d40ff807d176505c609891d9004605c42018081237d05c61fb82372241053627b8754826304c42e58023025a011c2eb85e312262ef45648bcb17922f1429483430f7e1fd43e68bbb0d6e1aec5db856514fa2ee2098c02327d2197409884cd0f5d04c601193f3025a011c5de8ac917962f244cd8047004604b45de83430386366432680d9200e0ed482f87e70f26215c0988319029a2ee2098c131252a50120a6c343038604d4161814d02921a3c4d441158eda07ac03781d9022901ce36187548047008c02380730eda05c41128227247a465495983d712be36cc70c87c1059a0dcc0f8894f042e31644f483ff083e41a210bd40f168e0b4c4dd82f5280507c6011817100e6089c4af82cd044a4acc91e81eb00de5014459876d0cc20d348ca8e1903b226241319439257e11fc09d81d7831a0e820b8c02300e607641a9895f03220d42089c1eb00de47e491883d710c501ce011831d00e60d4c113923d07ae1814166834d03ea1f041b681d70226011c0b84113a47a011c089803f1c36085c9628c4f0ac5075e91e8605008e07349298171923605c46168c59038627b20b8c9c502e2308c62f8c4f1b5d05c631b899722f101ce011831d008e01cc1128347044e48f495983d7132618fc94d91fb11de19b43ab840307a607c40eb89e1086a38648d684e909ae14340b891fd104a208421b8817187e2d1461b83b9187110d601181eb063a011c6b2882718be24ec4128434904f209c04592df10a6267a4f0cb5718b9264e0118227044a5014959923d068e07ac037935108064afc25984cd1166264ca284073804607ac03781d9063a04b40238351176607344b88073019201f694d807d0ea101ce011923123f2133432e40238046178c03949b9986627846114463820e118a039c353004601cc2f18351008e04b44898191875602e43b685d713160642039c047025a26e41a38023063a2f145d981cd00e6113c5df49b980461f6e2f1835083e326e45724023804607c44af83a584620d4a0f8c023046227bc1d287db063a04b40238ac917962cbc5db81f117891f6e18e812d008e0d1c5d943a593de008c4f88231074918de6278c3306f630821d2c12d008e2f2c5db812d008e073491d8bbf12264764a02865d07ae366407280a70f82386418d858105120e940818bbb19060e045e186370fb645ca4f8c02313de04b4023834712260734a028d9901ca029c18d82990b01088e11193d918bd0bee1c382fa93df008c118835093db316463d89ab18f926e65708ae927262ada011c02312be02041a949ab871a0d82011c8770102008a48dc9bb15c9008e1a9812d008e2f2c32e860507ae0c745de8bc52726008c9fb8b2e9133198431e880390062efa43bc08106a1209ea048c3e842f085c61641d798b231ec61d864703ad0e8e2e7927b0745200e2278bc48fa71db439146b39f721acc804478d8cf20412323c9b918b1180e31f8ce08497027420a414b8c820822096c12d041e052c323863f0c761ebc0a5812d0496501430186478eda0eac330865f0bae00144c5424b841e04b412580b90c7e4254200820f06a62112125c12d0eda47fa096c12d0c7e092ca02863b0296) (ReplayFast.packedGroup 6 0x91c01448ab96fa2e7c1bd8b888f0b4e8c8c14215842a41ea3a0d36317fe4d8c3c28740915317bc22548a58ada0a1244ccd23244202e4310488186863062068c0d10b0921de01482990635218e14b836f0e8a269a428c5a30e2a214242dc9771ef1085680582151f75209e6be84ea8403080441345918ace164242ac34315a1214e100846c905715e467b40118022470a413c2770e9116ae7bc85c7003915d62d58574849b076c126481984422062307c51d0c1d1d9e00287668e9300143a4482190422d1a111c98d044520861c489ce903709dc4ab4737806a206a385c0050e6d11ee1a1847a8dc31b8438546918d8e1a422bdc0050af5138e00284e2819b033445548178ec62bea3d0c2df0f411fd601b92e48fdb01fc03c89948fb71864309800508d914960f585248f9b0eac440467383ba19ca3e4c4a526791ebe7b090551f6e22548314707831606143db428b802a100401c808300aa498c3de80b100a6015c6cc877711760d44422826707ae3554028921124ce18743838a5105151dde30d80050de213dc2e44707802a0ff42008039010601543de80b1000a1c1c3d787770d4219e48a284ea8eef186c00287768f5f0bbc17381870302021c3db46378c6e14bc5d7478da5a218dc5cd475d85360b9234cd2d7008e14ac294833f16810d161a28a8e89db1174982443381ae06da1fcc0390d32020a1f6c75d1e190aa6215841d219d058e014816305510ee6090924887331804402800a86c336ac3f94249a67209249e54203a0fe3eec16d8f64822719ec3c640758f9a0e641c6839316d100862199066802b01d4010836104ce486c00a80a90146001425682030c2a186c497831b1ef20fb41a981130772100c44592be8773080c010836104ce044c959836b014601d490d80150152001425686150c3624bc18d8f791dea337c1f6831d0c3a02ac1d586550cae21742eb83fb07721bac87192bb1752374c2764361804209a432e83fb002a008405480a3040623142eb8075274a044c95993b506c2085c3e4835286c301d400a8203004202a4051821706a600143d7863f01a216141b0846c842f0c5c9f884ac82d31fd43ed4113802a0eac07080e3004202a40518005095a06dc055866d040601d4931861d0c2a186c1338985125e486c18e932b139a48d40148169100a044c4e581630a861d5c1fc92bb042e47f441587ed22ee13b6227938687f30ff487143ed930207641894361a86a1a1c6f9813a845312444a290f48407008411480751dea005431e82030cba23146c0836107da3de43d780610b76209a1f6c319034a0fe21b0c2ff0602483c4d3867104d108a601081dd002a08a4101836107da0a5c055828900ea1a2c276881707f63da23e4c373116113b6195894b0f921f6c2278ad117ca13b459b47c988721f248bc89c88f9310e44e34229802a080c1f6802103ba175c2ee8229054a11b41ecc24904d108a600a80210146077405484ad06c2080c462831907da177411492b3276a02ac6f0914f07ea3524134913307b214343e485431cce0fec49442298042028c0ee80a9095a0eac11488ca86c300840ee801505fe0fb441083610532152c1fa9478904f17743154821802a0bfc18180210146077405480e301c225c44e643ed840619721b0c07506a5080e010861b002a077430a892f014602a4256807504ce486c1018ef51ef20c6445d83530de20a641f6854a8407008400a81dd0c361854497836105320a6c2a586f109ee080c2eb83e70b910d8601082672436005405181dd015212b430d8615125e01d41a9831906c2159632a86570b7a23a21b0c021002a0eac05181dd015212b430d8615125e01d41a983190452099c055861d0c0a159420283608453077407180e100aa08a40db48178fea113c40b436186560d844a589d50fb61e3c6d789be902f205c6968b871a0a13b4585481786820cfc58c47f5914a0cfc1a28d3c8fb72fcc60a834315a50d86336894b06c227521ccccad07322e2a3e6cbaf1a7e0e2c66b472b9a620e645c44075802a008405480a3000a12b405588cd068e178c040923d25660f5c6cc8075063607f40fd86f10a96176623f813b22761a1a03ac0210c36185449780a301520d1c1d582cd00ea08c42ec86550cae19fc378407581c6038403a89cc8d2b4fc4383422981fe152a00ac2290bc608a400a93e88d1f274448c422980421a3c114869507f646c405480a30c3a1db489c85d7274a10041fa87c9280a18e4a4387db08da00a409e947309d51a568ad80208d1f0084a32822990b21a5434791d904524acc0109213243632549da863f0f5e448477a948b0b7a1cac0558015274a04b445c905d17524aec829468f90b21a3a212c42521991a3e3e6868f0d2a46c401080a9014602ac00a83fb0fea0cac9da80050042175c9d2840107ea4acca029487055200a23fad0bb085642ca154c00505520dc23edc57d0f9f462445846bb8d761fd2347c8590d1d1e5607f81b68d1f1f3c34a802104ce02ac00a87db1c320fec3478dab12a21e54866841d21891f6e1fa8ef48f9f21643e6c0150d2a46c44f5468f92161a3c95d47af8042091490d478397f6113c60246958cba1a543c1802104ce15923cacba9138115961eb85648f07008432e826707ae00141b6837101fe01dc2a547778de213dc3bb4361887227248bc83611829)) (q (ReplayFast.packedGroup 6 0x3c8a4b5c7550b7e1b220b6c01702da1902143c1ad050d0c8e091896a863f0c8c18f49ed8bde05424f0c0c927790b461688fb893331cdc158433393c20ccc4cc49eba22e414a4d6c60d23e9248622f892092e317bc222496990fe49c415949678a8625a4263491d973634bc1bc8d149157459c1da93571ae51cae650837b19ad04ce099872b1955211e1bd8d1c870f211c4558d31070e341a44fd1df0e410e0668583811a7d212e22f8d4e908f22ac1c983791a312116422845d089e2a1a422cd2715151f0e557837b15051ef622e8dd314bd1d4644380be8e6700ec0c481831121127624e8fea82fb05f45cd470788a235122c6c45b08a232da24ed0f9058e42a21fcc7c3247105565b48ccd195a055466b434f8536538216cc7150e1e255215cc76f110d0a4e22491ac8023100400840fd88b64aea079c45b1239039e89988b080230ff400840838e9a259a03bc56723dd0046008833b05260384071807701060d3c718905501ce0964055889f1ec20014829854b01fa1cdc466904b058225c2073c01106760a4c041834f01c2038c03b80391f6e12740029055006e38c40b7815d04c606dc07380f301fa1cdc7b088cd0572211a149c0110676020c1a79055007238c43de80b10e0e10a482e41538e6613aa041c15307560bc4008808300ee038c07080ab113e0d4c19d905f20aa3d842c68035000a414c2a580fd0e6e233482d904b07960b0414940838022020c0a9428b85b23d02041c039010609641d58353067641549a280390106015414587071ec2417424d88451b3e3eda0a9c15300220fe403b8005067603841d580390ea212764d6921720b1054e1a98011893a004403b815313da216482a800501c60384718884b033e26da24ec1530022038407180770756212c24e80050a951276002801101c20eac03b80390ea227ac008803901c603840a983ab109601dc014887b0ea2049c0cf89ed002a189c35382e7061e12724f6c35102a6001400880e101c601dc01c83ab1096152c014819f10f60c24458849d893a0e823cac44f18c51d0625483f709cd1cde07d8794891300543134153802203840718077056a122412c81530e6e00142a580fd0e82216482a88cd12e324c47db4741800a152c14c82e482a7004424480a301c2038c03b803906a20eac00289a50a9633540a987411161054e1a883ab0022038c070848900ee00142a580fd0fe20a6401c80a3134a33549a382ed0b46054c97a88bb0e721aac496c4b50741054e2d18011002a25c40a986208e83464c1fb82908913004403b84890e8224b442c90550072485c4db492d8e6e038c01c892d13d700140e9819f116124b6002801505de0b9414c802910f60c3c41cc8510c4d1d0600880770912038c00a87408fe30fdc2af4741800a0d441d5803903a625840cf8301061222c4313885105d9127600a88810c4d122607080e3007202842448737000a00a40ae81b701f60b92244c351075600143a84011802200e4041849d09121cde1d588591c611276008803901060d441d58489a68a0a2e01c8181030e224210ac6cd1f6d00460088039010601541fc828b00af21144cd4011842a00441fc828b04b20d440d480390106015415a84eb039e35f438382df2862015a10ac011035200e404181cf0e0e0fe412c828b0916015415a80579336085449884291f85014e7b1906520e21cdc82640118072020c02a80110912123c42c80390106014402980570f7a38c482a81b7083a02c42559058891f488c27544898072020c028805306a20eac0db801109d6015402b8d7d0abe1a140b093448023004424580390106014402a805300ae01142448859200e38c47b0905f20ae41540db90b10fe21dcc41c8ddd086241640f38e1927a1122601c808300a20154029805706321d346cc844b108a1d02008c0390106014c1a88055117613a49a280390106014402983ab036e015c008870702c2122426382df26561d34225824b074108a6425812a82e305c4247849d04510ce6374886e85f72f3c17d8bd486470ce419142c99e9a3fdc1648fd0882724b420949e99eca12347b549e198462b6c19f8bb693ab524c33d89b381fe03ec4d982ac93a316cc80649cf925a10624e6c2d513990cce19c833315c12736162904c93973ee46cf9064886b10d42a349c9980a116c60349c5a83621e2496c5f9125926fe5258bd708c22f524d4c9a9286126ee65f8dd3195526a627c8b24934f122c6cf499f87b652ba17dcbd905f62cc24cdcd7b08ba116c52b42d985b23f224ccd3231591265e669844f197126064c08fc4932732d465f845519811e3e13a930f04f90cee19d878f132626561a194149327381c5fb42cb85963eda4c6c9991f71261622384451916069c0d98d769237246c53149819ede0b6c84f479d8e36188a231c4630f3924a6494879692e315c4691923492cb221c3104955875625524afd13307aa322c3a3800a92af158422d816892a30fdc645494d9bb624624a2c9311f8d250e30b892f1101228e62688a29277113c6a548818172220a429c24510a51686275914d1ad6157a2b0c56115aa22045fa45618b421582494cc8b2265246e634846118d524666498a030ce1244e8388f63093e419240ec573103923be1bd8be8919f418c7b0849f20a9233682a8f61092a416a465c0b92145040e0ed81032672) (q (ReplayFast.packedGroup 6 0x1c544e286b08bb32a0c56c83a50806185c30f80051d2e01849a888d70b8e4acc2a5892f0bb21ce256eca53149d2a0e56c92ad159e0d4a0becb9902f9146654189de82fb14640be4ad984b2100c7dc906d1e36419442382211b3e0f749a4443188622b5e7dc906d1e36419c7108dd895ab25dc423494392860d42540c4eb0a422a041a6437586ea2cca568c3070699034e223844501a64bb2567c1f506992a1e2018977232e46b4658912092574d442014641950e100a219c641060a10ca423c92b108d04ce09980df14a205c2566c73909621a1a290c52109d5228e8388f6320da4194826858b11460f2a564c34726a12b1e1798a78957b07d41184ab99a522ae44234a97957a1b0a1edd4f507b625ec1a64965860e2592271c28109c609fc3a6874706aa03dca7c4a959f86425c1108f2294f7026466f4369914204ac25680f706350ba68d392c483630c041818369036206da06fc2e91a36399406f42e99cca0ba468d484b9096117c593843719f9212e516843714f5211e4258a9508a22a5a1d1ca8d0746117c4238d3a81fb03f45c04a8d955e117c6ba478788ba116c6e98a8c819f033c3c34abf80b2112a55ec45b16d52ae66e9845b089e14ac5ca49db8e6e21fa4e0c9db13812ade371817b155a0d3c03e4aad894e0b743434aab9b7e0bb252fca8b14be290a550c73f0b9105ee39e817a951f0dec6654a83a1d23e4424a90dc8d7b33e468186bd1ad117065768db08abf149439c41898b4635f42af8679267a1ce430b85c105b1060e0c48183036d228600788a0950327ac2af496b80e625aa520ca8914820de4540454595061512543c3dd09d52a0e6d5838692870eac30f8942880f0b742034a7f90de47a253ec4b10e410da60db8369133129e6256831a94eb0d742cc858f21f929ce1c38a638f1a277a52fcdd306f22a0a4efc9df14b73f8c6cf90dc94af14c42978b4084e309c4877472b8a2632f21c6ccbf0a562d921c0c72b07020e341ba8d2082fb2e640be472b8e5632b2477cc1711de2fca528cdab0d0a2942529c5230a622da2528c36d06d61a049b94a4f98623e4228cc5190a622e9209ac79f19ad02ee5ef8ad318262fcc09a80ba949b209c1a84a3f801a382a515c7450e9a01ca514c2dd115a05c250ec5230a3233324f5c6851b56453a45ec8bd055a506c44748bd86e222f40d6941b13d527cea0d899093671a7438785bf0e710d8617684c706c201f23a7c7450e9a1d3c039497d93660aba456c8ad2671258e2df846c8c871a1432184869243248453948e9a29a13a40a945fd8bfa462244bc46715e60d0c6544811830e2342405c18b030a2222323cbcf16620de45e8439b8c8e202c69f839b1715202e1c8838f175d1f0e25e93268f7f12c438f46fb8cfe0b9a04bc097112d1bd64b1879710151a2e26e896a868b0d144f946839812294c5f88e751805158e5f9838d182d008e2138bb700462ef221eca5b149e0dec52643eb86ce1bd218ad07120de1bec835414182820faa132c015000a09943df8683046a0cec42c843d0c2a186c497831505361ddc37883df02d21014408443d84ca1efc341823510b20cec9808a11063206cc89b8315052e06ac11a86d704d2024c3388563080a0cac21e46838f7e099400285e310b21a2c2eb85dd0caa195c30a86f111d224bc4aa868312f91a2e3df8265000a0cec42c83f50d16488c46284eb063206cc8e5833b10b20c5414b8a11000e09a4509832b2266438a3dfc7bf046a09940b48015046a3bec22e89f28f7f178c3df82650bae195c2ce865510b2488c27588590676001450e8a13124e23a42fa83a08f7f178c2eb85dd07ea099400383ed04ba231400a8005067621640b48315053620448dc897087471f0c545426584ca08d47b48be70c9a100c3df825920aa401c82f8fb7076e16cc1d147bf802a02d482a8a0907ba10a420e84eb20ba416429c93468b3729545278a5b0f7e2932132cf69292a175c13286570caa0054002859b04b21bc482a8e311f6e367c214867d10f226bc2c183c120b9166ea4a85e307ea415478c90471f6e414c2cd898f22be253622e8bc484cb3da42ce80050bee09942364867813e2532132c6570caa099c6c78867035a059c89b8264907b20f43654a23831a49221f5c0d307d52886a5f94e7147d236699888d91ced286604c8418885f296c22e8c16884f28645fc838917b10cf6217833d084e2c3a19ec33d066a34f2125d1af1b56092a50fc4b70a8d287642c8aa10675229e46188a6885f119c656834315e9109e19b8b28884b2874213842f0849287686490d70846433a50dc4771da128661cb839117a1285e25384a505de45aa50acbf11ba63012509c4b7096a0bba471d36f11c60db2351c69d0d4611b241ed4ad1079284605680a50d29109e86284272181283e0e7887b0161205643c8d0c868b205419f8344941b0b9c75982ee9417045c2604855982a2fcc19b8bd4902327cc408845710aa3002504ca511b7a2952503c457197d079699a81e485530aa489790c882db00640b64a05a58e2f1a4ffd1b910ce33b237ac5ff0de927f6292814a93f7263c82949f9831a02d24f5c737055d24de6cf90b285a3445c4f582d120e1145e8d689370a2d27de22580d3246127d6437846c93e7288c52c8343149d27c63668efc93df16f46ac4215842a415210ecfc3043a) (ReplayFast.packedGroup 6 0x8f404280791366001427180fb053a1fb40cf80a50a8a0e8207dc82b05660e1c07f80fb100a0e1c18e844b034e3a9428a850f0f0d091e2458898847b17dc123823d05650a06133828092b703c400889b30c8a02546d184b7074122360e58da888172ae42054125839e04944ad888c900b386440583a08c8b01fc6d387ec848f091c14e87ec8133026427180f1002201e403f89b3000a1d1c39f86170c3e211c32285ef0e5204f407784eb0a7a1a8c3904729819e067c223409989c603c44d98011108e01e403f89b3000a185c222844b100a069c04c80cf01de4d1c777853b0e52063a512c00501de067a4d9c081002126169a38805025d250e38a89b289c70fdc078416d82da082213fc1330461058e13f84e329b904161b4834c81e304140ea80f123d203c42ce8105130a4cdc05f80ab04ce1dbc0b1834d0756221c181913101be51a20b1c10501e21dbc2ce8985266e02fc2f980ab04ce0d1c959891706e2058c9268543128527ce1fa89a792e2211a4c2c0f1020a1674851933707ea25ce22288468e1b38ec0428de7134e4f3228fc51f1add1afe1ee8846854b0a94563464b8ce22612193c4eb262a0d320b1c82b0e1a1d420a0c0050ce2027c0b14105820a050407880a3015200148dd91e9134a16eca4383270a9518ae387871512e50c9e1a8832725e912ae48b8a7e820b0504082826702cf4acc8d7410581e2089c0a086170b3a176c13392ad000a1ce408283f52566501448b94870a9604f424082910c9623740bd84eb156e11e41a682a71599041607885db000a1ce42ce82270282099c95686170e320fd49599405122e521c2a5813d09d6504c25084b7052227cc082862b06990506078814123d216e440e859d27d646ec1fa8167000a1afc4b584ab11e738641d044ab92e2112c25588f292d70d4c090896a8d7f220c0ebc18d010905060b3800501e2089c2ed873904ce02941fa8141150214f496d872f0741050607883f502ce02b40528267000a176c39c859d044e185c1a3869f02f200a40a08e19253e289435f84e909ea139c0eb8642944b13ac090853d06c105060678141088e112c27593470a6e50420bcc69f0542377a0b3c0f102f2099c8d78dab035a059c39783f5088e211a35dc7fd108d05e60bc80050c2e03c42ce86bb075624bc8dd93eb1106266c0c8842913611aee0bc835084bf37543384179800a03c42ed86170d760ad4a6181790d46118c8a784c70a6e4d1c54b946882f305e435d82b5298603c4113820f0b3a096412f8a2514533b7c2904a25856a118c8a78a9702e2272a12fc0050c2e167449783ab0e36220c231884704be13aa48ed20f108d1aee0bc8347124105e61a6800501e2176c39c82590d3e099c0bc8ab704b203c400285db0e72099c0bc848b0cda083c18e850f13962ac43c393571096297c3f3845f115634ea0bcc0ef0d3e083c18e93cd29c205e451489cb123a1174520417981de4f3410785cb0a1e22644e5817908ba24720bcc1790d762a2454d8a41287e2a7a35dca4514861aec51d4179945a116c517410d94ee29bc2978a25147229dc534810d03761d640bc4a319336211c42d8f3c871b294c1c6427f86aa09fa48fc91f14612b760fb802895b301f49148aaa95ab44844d186ab09d64cf47fa867509cd24c67d4893120152b261d5834885270a4c2014ab9a2664582543c64912a91246a138491285d293e01880351de103c613380f09417220438c874e92d70b7452640bb8a4602ea4b3cfbb20f6088478e43e784f204ca16ccf3d133509c62e284e681eb00fc3208da3016103c607a800504b20b641f380a3015202ac4b382311e7a09c4078848b06a2269495988630656272a078c31d0a8e03c452b8e0d02e225ac5274271863a02ac79e82310152001417182dd143e4354959840306d60cac8718e1907c2152c08d80f114ae09c24b5ca510655259e16c83e71056075405580f504b2259c9598403026625dc91080c912721d2447387470a8e05c41b88a7292cf0b641f380ab01ea0b7450f92b308060dac09989771c32250e07e90e289830294056802887cf259c07a840315aa04ca16cc0f5000a187c30b8a0b0172250c042840307ce1c3c38a869f05b225aa1f3c0f5098208c4505894308060bb41a88005069e0a6439c83e70a952a0e16c8350928703d450580b9015602a42608f3d0462001486a92b3128604bc531d34702a2388a505c4c112cf3cf4118899a91330bb44568b248983187c07a84c1113204cc20144c1800a03d43d384c1014a02b432082ed0806171c0308739054200a23d3c70f0e2a1a7c2af464183d601bc50544c181ea0c74201813312ee2ae2099cac91ef103d61d28133015613044cf80f508062a0c46b85d988c62482260c133015a029400284c108062a0c2e3806126a2235c39c815d005211fc09d44c1826603d605581eb00de0294260818701ea04642018a8326a2190421942c1858227347da4133874a17640f5806f133e20ac3d380df1b56150c5318133069a259c17f836a92cf06b40d184e912cd298e01f93fb1bc203d41b547a78bb220ac0ea8a6305fe1e9c00c8a830419298e12c85d903aa267c56c8463150e151c56e8a62950f122c543835295bf41947b19071093e272a56cc129100e122c49c8209150f083c4e545d9874a176416691d5152d2a0e5678a86938b)))) (q (q (ReplayFast.packedGroup 6 0x3f4c532845918c128c61bb8b7c8aaf11842ab49a787ca135c0ae80290532045c09d47338d1e289c23088c08b930fdc1f34395844a17221bec39510420df45bc400f801e378a1cbc38906fa0e5c688411f823e0464014441b99da027c3cb92fb083600a41f08c8a8bb341943668fb887cf0fd411b42d98e66241c0c1405785b2529402b83e70f0a176400884031bd6269a1f3c3e707ee0b6401d807900ae212a1f3c05707ce02d24d3c6bf09d50f9e16c85d900ae1fbc002811d022e0f9c2ce917b0ffb1ff442343e78bb20b6409084eb294a1afc20142d980ae29d42ec83e705b2269c176835113e70a5c64a49a780ae0f9c3c280111462100a453c39f016a4a3415943e780ae0f9c03c807f07ee212e4238005073e1ca21f3c0570fde00141f3859d22f627ca1f3c0570fde00141f385a507e218942fa89a687cf176417682d9068e0c7402b87ef0c4e2a04937823103d6100c1e9813300c20f9c13b8a8502f62a3422490ad19b6324c453836522da06e43ab884a951b44cc1d0484b889242b4649812f08ca2ac442583b5151233a42688d3295131174a644a858e321c4c345888290971f9c40984cf1096117422d8aa29503176416c8231068e211c4bb892a85b30bbc2ec42b980220b62157c2b9202d0ab615782ad01fe46ba53ac5a50c4a17d43f7800507e2269a4ecc8211936276461140eb8ed203aa2ecc5d900ae02d250ecdd50f2d09ee13d93bc8e5728743958cbe8bb3176401f80570c4e4d5401f80b3011e0634a0886ba8bb3015c2ec878500220d4c0f68405137d176602b85d9073e1fbc31382af05624a343e087711a2e01fc53a4a679502116c22e8a669503299422f8c7894eb167455e4a458fe213aa02bc14f00ad017e2b986c12815015e02f861f0482291453a80570c8b1904052864504591826347845d144d017e4158057148a29d46dc81211b96045c08e80050c82061c05281810a9a00a4116805f0c12100a53ac2ef1489297e0f58a57a98208ba506c0ad1131278e1fa82348e9f1cf43a744ed89da0cf24b4c9e31df51d4652b878c840f46bc1594057829e0b440a7805705de2482066c0110809015e5228751029e0b9c02b829712d2053c3a8861f0481015e3a880cd029e09042b3859d040e015a120c011000e266a066c14f05ce1d440668297048225a650f860912d1252e195894b087242da4b4c011080a0cac4a5843920d50906173829b01ee001452f8123147903361d6814f05ce03dc120876f019a25a2120c14f0ea2187c1208011050f10144cd4241a06a4fac40e8a0d04820a1c8d74007880a40d40034a5f8c3e15b40684a5380f207ec09f808c926f24dc7eb47518ea229160a782d11241290e1fd83fd046d28ee0f689208ea3053c17782e7147620ac3b78db9148629140918751141d290e0a78a3b05de290c1734a3b829e001452994ab0e72176c51d4a53829e0bbc17380f723be2914740812309d21d0c523d3451186283a522c14f14791d46187830b0ea208ba521c82b01ee0acc0ea93452492099c0488a4124ee02fc11746b5925e1ad2121c24315b90336066924894830acc066820c947b0bbc01f87e8947707f41174535995e0d0c57b451f8a6a147a51cd4f3147a2a141bc8a469467291c5488a33051a2ad2517c7e70fa24d0a516d49f115a0bb2515cf911fc60b6c8774985855a25ce1d58303110d256e2a3853f115a320a48ecd55283923fe289852b16cd226676d8283076202c2402c3f112e5053e04c83fb029d034e2248f7901a51ff606785ef0ff90e8e222844700b251720a7c14f06a60d4400883a31e260b623c3cfcb0051135635c81371c82135215ccf5505b63ea20a7c14f0b0a02620a7c1eb00de1e1c00280990b4a053c17f830703fa0ae42518acc851f00b414742b9857218820a7c78701320f3c0f5806f029e169425984a309d2201431081d510561dbc47f4805a6a2001430b9411108e111422580591309053e04c814f03ea16120a7c099029e16161fe8230829f07dc0fc834d013216941d6878707460f3c0a7862110561dbc7558886829f0bb400287390542053c2c24787a57e02622a2c2dd2551081613b820489c70fec04c44418b0a0832205c17b159900860108ad68747529404c435da822428a07dc00510564cdc4d340f194ea0d747f8858b1fd90266078801101f6026403c8747136600141d083a3144a4d1c50d819e874703c400284eb144a4d1c0cf847d1da1026604c80fb0ea603c44d980050022089403c807f0746102ca7b8441144a4d1c478853909d614fc20884a88817483c20543a381e2143c04c80fb0e8e26cc271831d04ce1514a7b844728d206b41b887870745151600882251366247228ac76f09d628ac27344fd951a116c22e8ab28503033c22540fb81e20264415801101f60a0428a92c51366138c1a683ab060615143b78755108e13f4222454581e20044112826701f6138c54045158f7203dc05287ec8503026441580fb258a03c4140846313662482140c0fb01e2004411289b309c60a04a6180a50fda04645404281802208944d9886712e503ee0788099105607544d9800509c603ec2d1823d9012269a07dc0f100220d1c1128099105607544d984e312b60bb4140823d010a091c07d84e906c21dbc42386c90eaa1114a5a8d6081f709640788011041e272c04c882b068e) (ReplayFast.packedGroup 6 0x244096816d145a05c41c38a5a80fb24941fb83fd000a13a455682ed00fa021446182a1148e1ca4405409d8a122324282809d24ce105a00ec10d00ae001406882ef05da055400e810d01a20bb417780570c2a186c0028351125e3c4c14d8f3d0eee1bc41ef8a08803b03d4274848b021a0344176805704624e3c0f5806f003a12cc1e783f10946291c1eb823103d60bbc9c782ed05120c7415a861504b205bc7688267230235541d1819d0322030c31f88988323083c0c8419da6d22a62061c19d108a2a6464483bd00421f9c3f187d10f8e0be40618cdd06f633d20e4cd67039234020cec90b154e14745574191a12e3f0c84d90911eda162c9d4401d821a03449c780f509d2100c4958a8d04ce007207ac10d01a20bb41778057000a03d40aac5e30bae1bc414d835081eb04340688057000a03d417682ef0c2a186c27583510e9e3c4c14d81550eed03d608680d105da015c00284eb01ea0a7c37883e3299d05b63c692d10c6d03d607a810d01a24e3c176825926724afc2a3817114e503d608684eb046203449c782ed05de015c07a82671159041e0838a9b08a63512083c44f08ba2a4a07ac61b0c2a00143a78267015a13d4a7184e71c32235c1eb863f12b62262068c10d00ae185430d800501ea178c2eb865707ea1954378819d024213a425b812302360a04068893f053e25541a882e681a3073c32a86570b96529408386150c3600140ff83510756255406886eb02da28240c8851f15822ea46b88b8b08f62e820cec19d00ae03d42f194a503e604320ffc2e704ca37e447c887e83e719044b5826481eb5294086825901ea048427481230236099c924809103e60ea41b594b1148d07ce25b92490122129c1df8507011e4d140e784e9091607cc0ff83510756251c79e832b1382277a0ffc20f0baa1c3437741f3846e10144a5832b02d21a644ef40f581ea067607793cc81eb529427580f5033a0d4444b419d81ea015c30d8615000a0434275874f0c82101c50840f5821a03d4118415587c61bc2092c52b182d043608681250022015c12c83530676055413394c30f5e12cc1fd83cf043e0f5c8e080b082ab0494086833b06a600442748057000a099c05680a502aa12ec1fd81ed07ae10142338d5514962b2c5e88bd317b22f543c38f4b08d621320aac6150c3609942d584030bae19544f785650de207fc0ce412580ae178c0aa8d9907ee01fc1fe820f021a122c12c800503e60494112834d0eee0a9406f89ca824b015c08681f302aa04941fe825909da1eba092c5e307ae36641fb807f00f2186c00284b7094e003c3dc88c90e5e17ac3438661088a1bc43bb874303f204920f9c0570bc605546cc83f700f2043400281f3044a0d343bb8381014a11e415387ec870301e41c041f387fe07cc0aa83fd04b21ebc22e833c87ff055403c810d070300141ff41f3800a055403f807902ba015c2f183d707ee0ff4107810d0916096498283ff03e6063c13381a7126e07b46aa91cb0702113c53641f3800a04340aa807907fa4c1402b83ff0bc60f5c107848b04b218142878267126e07b46aa81f307010ffe052811e82ab015c2f18155021a0f3c11b834d07560ffc7548a0e808f19b451094f1123e11d44d58a8b008e20ca23aca3315490ffe08680570bc6055425d8237069a08c416681fd03f624ca0aac87d00ae178c086848b0c2a186c12c8005046e08c418e834d059a24bc0fe81fb08c61bc4499826707fe131c23284750d0205541b688ff01be277a1ffc54312ea0ffa499c10d000a015c3788479815a02940ae802908f204ea485c5290a262aa243ec10d094e015c2f18005046e08c46cc83d7151a21f437848cb803a24aa086c10d06a6015c2f1810d1b32232c11283f7064e1dda465c00500ae043427592bf0bc608c41eb8d99151a100c37884d710fb0b34343410d80ae043495f801109d6186c30a80050e9e09940f5806f112e21742eb865707ea1954378893f1a923fd443e4897880a100c1ee8a08821b015c2f18605046e290c03f83d704ce24cca6d8a9f1196023c0488467092e0dc408680df1216114c44b49338bc60f5c6cc823700fe290c2e48005014a35543f684eb15021d046a481ed08fa2bbc50d872b0a7e24ca540c8a126321d0253bcf3d1411286e50d8a77197e14bc66b4a778a4614a46624a1b943632fa488c277122128e695d845d147127162d186b122d22714275867929c529a61ef88a8843f0cec06f821f129528962018f7904c91e1e5e78bd906f62f4231ac2a30f0d157e34e870f0e2a157a174c2e901bd07ce5358a7703e629a20e0ca7115ea070466b8cad19420e0431a4a1b998a32740f98caa93130eac4c448b39166140a194ca8106511f663ec81ec91974d14512451f8a56147a1d1ce9f07451e9e0ec87a6849744cc12548a5802a232a240c00511490e5e1cb8c4e82cb0594240420580b208124ebc5391435206e0d6881a84f717ec13d4925868e004245fc1dd117d10de0ed892486630cc421b498b839a275a475c0a111d5002e0ed800a93131db44c544d3839a134a47cc1dd11f117561d585d48f2302543c84935931219722abca9d0aae24d2559c59d1547176c2364a9f83da378415e4a91927e35521cac5db07ee0e52546c5db0806171c118492b925608c220dc41b05252a061a1939094eb0f8414044599bd2)) (q (ReplayFast.packedGroup 6 0x65e00e8e1b027a178c00291950806065c33085a30ea618fc118892b11ae46b447381331d5213a4152c34b08c62c94152437ba8e217d49a58416869702d401f881086131b347e142f99126141a179c88712c50ba66118dd318590b665358dd314e10a9665a8a0714dd09d61eb8720827b004409e421f90120e8209ec275054a168c10f8005027a15441d78a8285871fbc358413d84ea087c00e839f027a02d2152c21f00ad09d60aa821f86a6087c13a801d0be2168c00286dd0c5109d610f801d000a0a9413a82a78b46386c35642a5843e0a943b6869f0cc2175c3ed42a5843e007400285a3099a386c355880912590a062d1843712721aaa10fc21f06a509d63b686610bae26241a5421f8022087c00282750bae19544c4835084eb087c30c876d000a100c6d989350cc204cc1a888bb053604fc0f9421f8022087a120cb251375087e10f83f50482087c0ff83510756195432b801d12fe17dc2fa888722ae111418483a10a06202a120c21f0cae1954120801d12fd09060f5806f0bee221c18389ee843f0d4c201800506a20eac0ff821f05ba04740908a4d060a3de4030866f02ba061c0db421f843e100c12084eb07ba135c0b883511e263cf43c1424186a2122c15a82ed1e260a5c79e85d911de117421e40af8cce02ba10fc35107560c7400e84cd03fe087c1768f13052e0c04120840309d60f741f28c9522ae202a120c50f0c0a14e479e859b08ba2fcc4778c17111a303a10fc3510756045c08e880f080e14b416c41ff803a02d20f9c5eb09ae36220d7c5f30d16221a0c4c6c504e9055600e8626827b00743f78591063a00141a883530756015c344871b1be61c3c40486a710a248bc18386c70c863cf465184910d0504d657e8b0a81f72a34465840281773c1c79f82c71e55011e0c48134803b00140aa801d0b46011c0d780bb027a0eb407d86b111ba192430e884681f7185c07d86a2835f001400e804702aa02ec30b81af03e62acc34e867b280d07ce2d1813d046e08bc2af86b10cf229120d7c01d000a011c30b80bb0e1e1c540aa81af15661a742ed813d15de1874200822d0d1a083402e89c4835f08dc1178079033b1494106413d8c2e1e9c34f8ab3045d02ee0238155003a18742d18011000e02ec262813d06763edc8298f6105aa26fa05dc61d0022168c003871b04b202ec0ce833b1f6e417482a8d9f091a122c36c905a833b1a9c3d3848e817721647db905d20aa367c24d80ba82ab011c30e809902aa4afa0c8c3f1088d055625c801c827b1a9c95f40fb8bb607e4117409d8b9223a42754047803a027402385a3027a172407d413d803a027402385a30481030e39e8aa0813b00740238077813212e47064047803a168c0238077013a178c32b86550d5e39ec40a80c3075a0eac8d880d18802099204ec077003a1abc04e8077008e185400e85a3046e01fc11780790b921aac4d184eb0d2204f4106863f0881027603b801d013a1aba061cdcb05c9027603b8047003a02742d18dcb1b8d027603b8047003a0274170801104ca168c275914d15a902760238077003a168c6e34077803a12e42458615003a168c12c8005094a12f425a80c3258a399c33b8077041e034403c807f013a099c0aa89e7014a05744a0415585d203d452d40d18bc6011c11b4077803a030c96286770cea01dc023801104ca07ac037885d144a099c49c40c3803a12d425280470c2a001435086f10bae030c11b83d700f201fc46491810741030e002801d0d421bc42eb8047002209942e38402808f007402382e323e1011e0aa8005003a030c02385a30d5619d499e8edf0bc6185427580d1046201fc1fb83fd0e82139c17981b313ce472c8c48a3921c5034602392bf0186089400e80470d5e13ac0aa80050b461aac33b8347267a268c76f85e30c2a24ac31f885f215a462446380d104ce2832068c25901ea03420aac01d0186011c2d1933d0bc618540aa4163844a51749af892a82ab05542a3404782c600742d18e67258a030c2f183d7000a12e48d184e9069a011c0c883db0356279c8bf80f48323122c1078259000a07ec23c80f50322272a023c5a31cce4b143028005008e0f6c0d589e706de037c835404789160c7412c8005044a07ec4ef847900ea117402341919986121406f41898f3e144c66841638186178c00e85a3000a1a8437884f71b32058c1ca823082c708942e3807c8187007406182e30d5e007425e80c2825b158c5ea40c381860d4a092c439024a2d02061c01d000a030c2eb86570caa1bc443c86790cee1a840d781a9025a34dc161412d835e151c28480f51c99030e00880c3025a007416f800504ce029495f80ad0806293489089a70b5505561eb8d990a7e320c8c4863d047504b600e82df000a1a8403e86f10b8e12d41a889e725e904361d583508187007416f80c307ae099c1b640f58a3e2ea45d7851d1749030e00e82df018629342a3801d05be168c12c800515aa13ac0b6933d03120fc4068ca390a31030e00e80050d421bc403e85c707be29da03ec4b90805007600e861d00ad007600e8401021a004403c807f00fa0b9c177822f03d601bc45f86451b46283c274830b118501f600e810d0022015c20083d71b320fdc30d82250eee099c0088225124a01fc03c820f07ee0ff412c800511c6058c03e84eb027a1fb40cf80a51b46) (q (ReplayFast.packedGroup 6 0x4b5412e829481170d1c00a823104fe4acc045826710560754221820d054a325a045c23103d607740558259056a083c00a80d904d21dbc04580fd07b20a741b3854b0a4a011414f846d26f20b6421a816d1e463f0c0ac90808117445421880151a522c54689808b064250fc5bb41f7868e005411892b3253607ac0fc876f03ee189c23b8479073634a414a8391071e113c5cb4479802a189c150d115054111de22489770c923ba42d489fe854300546948b151a26022c190844f19e107de11881f7253603240ee80150152152c14e82a10af6110c2d480fd04d24acc23a83f112bd11d68378455884241a2221c5a501310e0e1c18fc688833c94841804d05b110f6259840288730bfc4be409b8602026c0db43839e4e0564842436190860d8422a865286f30054591853d0c4d0d861bc836116f60ddc5c3436187060e3c682430590420c141b089d88867266418d441b8dfe1c048504417a1321bf484d43eb8cfe0fac3aa4411903a4c9a203cc2b0a2230b21ffca95284e0c221f1c7ef0b2224121edcdd318b50f5e6298dd318d10f2e6a3844f1ab50f1e9de8dc90fad0efe4148d12877b0f1c45843b9800a09742c08901053a4c7a1dbcbad071e34f21d7c96f21fd01860ec806100510e1e2b383d086f331445a583791885026e04d8365127a26621bec53d0afd0deea448baa84471d0c27941b9844606e215fcfb920ca1acc36640bb857e02ec026849d0176367c6ca8b8d1ff106e60dc89b886c331041bf8b4886631cf43a2928909861c7a193c5970bd90c161be89d885b33c9484e92751f890b4e4c18fc70b123f12161c58d132d0afe8558ff3058e4402153c6270b2229f2152c005107e46bc95e81d508d9081e31387ef1a2e081a14ac4430f2a31e2140d07d0d9a3f1a11ecc130c16305a10fc70327f1036e015923d01b60d4a0f9c005095a10cc18d413d885241f206dc21f01b6178c1a8802b276a04f42ee85d707ea1004140812109d20ad4245800515563c4c0b0922f047a24a412e880303e626c2140c21f024204f4245850f01b610041fa85e306a23c4c15a802b063a22c4494825d0f7a07cc4d88bc4847b4b6c393422b986a374c61d421f816a04f6015923d005604f41a841f38856251209ec269027a0bfc14b825f116104f6a6c83b905d9036e32e802b8392036c09e802b044a00741fb84e903e6168c3038edf0a421a7c10f41f380ae072606d813d005601fc11580051b320a041538a8104560a5432684c9044a083c1fb81f3054a07242d18a28839308f401b82af039220dc41d87730fee458c1e59087093e3d9a153c13d005608ac14a822501b61934264820f056a0fdc0f94295876e3eec2c7907a83e70a9411e82950f561eb43b9877503e6420c8b19012847b08f47e242a5a0e6402c8b187fb10761b2c83d42938d9a513a140c4e901b508f67de8fa91c021b2a0e5c71b00ad036e275802b07ee036c0e5421f8b4600142c8823c839704f4015807f00f2007442540db827a00ac11580db000a24d41eb869d003a1db4390853d0169036e00e8627003a036c0e582a683e7173c36589d08397001425a801d0d42133410f41c9855e4c0c4c040db81b604f4015822b07ae01fc03c801d000a07241cf819f0ee2480c1cb94688393007409e802b07ee01fc03c8005073e067c3b8872928d2239416940db827a083c015822b09160ad41a383d707ee01fc03c801d000a036c0e484a70242232407a830883930d844948ad881b704f4107802b09160ad406d834700fe01e400e84b705da230c091c0b50316234208ac2bf1ebd00ae00e802b0246168c08a81c909d20b0a0e4c005003a00ac09181150c461c3c38a879d069a13ac1d5869d039216fc10f41c9803a00ac08a81230f3a04f400284030bb6087a0e0c1f5241d06e645789dc832f0c9c275834d060a139a0b5c2cd08c5058e8238d94822b001409e8123022a1a7c54688090e360e82091c02b00ad0456015815481e324ac149823081d30cc43f340dd9a7a2c3c674898723da4d0a06dce3b0d9a379a04fcf63139a3ee2015c13d0bc608c404f813d0bc6100c015876d232a239c2e083a0813f04f42f180dd0806027c06d802b0c32001499282310c7e235c03081f281bb04f42f18231027a00ac06d81150699036e09e802b0eda18642f18347013e08c433085e30c7e058a04fc13d00561db48ca85e3276500ae00e8e1b027a178c0cb873b0e7e1d0c201802b013e4b1411884eb120e0f7426b82cd0549027e201801d099a04f41a384eb07ba135c118837b190a0e82015c13d0bc6065c20183d30e86007470d820f0c0a0c74274809f258a0d341788231157a3aa48d68061059a036c1a5848b0e761d5c0028463098e119c18484652612011c0e583b5199e104423b87e70f2e00a4409836d0056133c64f8a8f1145036e245850f094212dc23182d905d20e0422e80dd2612335c0e0860f0dea333204fc4e9027a178c00e8005068e027c25384b70246046c118892b083603ea04fc13d068e0ad4274848b0bc6065c2018743003a386c266820f063a08c449580fb00c20a4c14091990bee027c12a8c9301e205ac1c08387098e11dc0a281b7016a06e40b782ed05120c241d180db08ba10a483f8fbb20ca3d9437f8e6101d207221d1c429072b3eec46f8f6486130c2483c43878a7202d21c0c9f11e39) (ReplayFast.packedGroup 6 0x63494d88bf04c63a7448080f9112617841a680830635003e046822700420184107803f01564fec07c8de104d2219c094848b04b25014959834d06361d341988151001d023603080050042005404680e9129e170c31381cd01420634a02929b046203944598e9d0f820b3453d811f06d64a7c95f82c31d36311c87140e980c202340028021007e005405584430132099c1188129100e378426584af01760d742e39221041a102c3b78964811b01840028021007e02344a785c3039a02840c69405253603944598e9d0b0222fc08f80f9078e0f0c17c8725002a09746da8725222a30bc6358c750a3631fa046c061004200fc0558129100e378405d92b3046209a42e3834d157a13a41d38919087d01860028021007e083c030822701d203ec07881cd03a60fec1fa808c81f7501400280150146026495f83f3290e0c8a074c0610042001401f801501d203c40d381cd016e024c04a825d052a0fd422340e980c25014959822700420b7401f831d014602ac13488670bc203a4a4f81570a821c9433682690472172c002801507ea13aca47851509ce2c5469483d90d6e03f4137832f02c503a6a02800506460fd4a43406180420014074806101f6073407840fb804200fc1a380e900c2005431380b9002a16441188dad28a1018601f80150146026411880611b9503a601080e9068e001401f80f1039a511c05b8093097613a407d40f1807e5014072890d12c103a601082dd068e001401f8015014602ac134823100c228fca4f80f1125616a406494ff048a15ec13c84eb0e9e1a1c6b286e30bfa03a2078d2b304d20f442b3820d29fe09e407887250f4615040ab823b226503c61f892b304d2001400a895f01d303f423a40618236018405dc4bb0805023615a80d9024e122c0ac400f801e005406c91eb07f60fd417c82c301ea02ea010c0050042089c107801501b2178404680df22f61fbc4f692b3280a22cc07483fb211a0a5469482c307120abc10189130c5e3c6a074d2b3002a189c68b820f01b20ad41a382ed040e074c0b784d30a7a4afc846824707020a4c1ca40df802a138a046c021044e023406f8c3d1b060fec0a08015056e0a5206fc0df011a0084113801507f603a412e80f1058634a4101838906c503c6065920f01e103a61078015052a494c0e681b915bd037e04680210bb617840028227063a00541a381390e4a30f43df850f1b061d5c959940507f603a40e680a701be23c2074c66d01d2050612e8797116104e601082b5011a089c107801501b21dbc959940507f60ebc0a08139039a029c478929b01bd04e61d78435091604e20a0c0d9286204e206fd25307720a52046c0210bb617840028227014602a4134819301be30f4258834d1b0612b41fd88b1226602340a040df81be064e01082690bb61784113820f068e0bb4124819282730fd409c4193856a096406c83fb075e2c941c08281126221cc0b5c42b1f75037e010940504d202a4113834d01be219c899825f011a19ca06fc34d0bb617841139405256602a40558005002a0fd447b9487291e22e4161816b01ea037c515416b84d200141ec867311aa11b20b1cd3d1ae6347c6b683f92951056684681398702411c0b189b481d730b46698cad16d203ac66640dd9ba60562045c6250bea27b2010c08b039a008495994051d3a0054118816b0585022e04580dd004204e20acc45b195d04e611892b3059a0d348db846313b20562078c0930e59022e06e80210462076495980a9041e0d3416681fb03fa152c09d847f0e721c9404583c51205022e06c83f11e6e128c2b484eb099211f4148854102fa46040458e8903261e040178421059103760108231059a008400a80dd08c6189c00a809908860c9485180f081bb008423180dd027206e40acc2f1041e413478d8f6320e20a3c7dc413984d22af495983a7123203c60a8808a81bb00841a6408b802a0b0a010c015068e0bb40458021039a02ac06e8e8b1c6e1c943f782b281bb028405381dd068e061429d853d0d0a13ac254887104624a6c099827104190086176808b004203c405c8289068e0ad4107831d002a036411892b303d6056496681d30fde1644a2891df040e290446d858708060f4c54287210eae50c41c0830911e611248568d5d025e119406e852b0745037633680dd076a1f9c0fb83b7071e04e20fbcc3b09a231ba0acd2b30cda02e41a3831d002a02a430f809904ce3cdc95f83f1054a12cc1ea812f1a522c540ac8ba71ba505664558b75145e3e02078c0b9068e1c940ac81d323be1c7c39e80f081d3005411580e908b60f6a074c01518b231ec57280e9115503c6966823101e224ac106804109660e1a078d2b31b5a3b6c910804101e2100c48184eb11ea08ec1258cec82b319b4392850f01720d1c15a820f063a005406c80a304d24acc07884eb086a35943ab913311ea11041c18d29162a19446e983b51a2603a467e40f1896613a429b892b1aba03c2010c08b01720bb41a38159004200542c887ef03a64b341188a41041a236c2018a8503ab4194214906a804302e400a82590152187c04c92b307a23cdc1f884b307aa04bc8c9802082b3022c05c83470e4a05642758d65046207ac1504159868e12cc27480fb0a6e12cc64984e901e1022e17681f701160054313834704624acca0281331166517410683d50ae2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4416140dd821a001438c871313660aa406e86170c3e10f411b93b11ef22a1c89041f581721bea075c01515de0cec4aa81f52835037600a853d055214dc28784b710ea07b423380eb01ba116c29a408b802a022a154c10d03d601bc4d9800f03d601bc150888106a50a861838350821b043438c871313660a7c21e89b3002a12aa14fc9b305270a4c14ec917001d0a4e4d9822c821b043414989b313c50a4e0868a13096e0fd408689b3002a0cec5f381ed17aa116c5eb410d802a0a3c05c8293021a22041f884e9096e02641f1830305d90a4e4d9800f035206d4915428f93660d4c994800e836319fc0d8428b8bea1faa0fbc1b706e207dc3aa420388ce30b41018c28851322d48d742818bc61b5a13fc71b096a386c6f7427185de0b9c01f8e1684bf019c390862882232a6442283411411019e2f9890e80130024033811080e308841ad814710c201c2125c58f044220f2123cdeb257d08ce00a801c81bf037c04c422389f2324a0e4c98d116e0a2a081c01507f60722040c1d702960204081822327a20aa429e853b254a4602111c0ab0466075ca12826f09d6088c3b680810d7e091c273916b057a2482123c00509e908ce0eb942509d6088c3b6917d11d20f7405588468447075c38f86e522fa040c0a591810551040e04080ab09d9020611182e50102040c29d853d044601440a5868505de1a7c38b8711048e08cc12580870a1e02ac05681850316224477d88cd1429092e6fc89490e12006494b82b2846713ac1d58232848f13ac42c811f0467054c91186c71ef21c2c3aa40818466040c29d853d04460b943428051046e14f427580810fe21822119c1030446075c0a582331f0e10ac7bf4233829614ec29e82e50d0a08cc861842b21a508ce0a5853b0a7a0b94342816f04b20ad410780510b2608cc12380331caa125439a823707ee1f5485f42479e8a3f6424a8fda846708cc8f98f448467367c7bf93a92185040e02881d7044602b400280a5251208cc31882e507621c94352869f0af6279c2bf8269046e08bc02a935102063d5a119c1d700a21b5c0eb80ab02964f441a2856108c205a2111c05103ae052c0028117031a4a2411180a50c82061c0c08a110a9a08cc42c93d0848b033c913421792d2388a0a5c1d7042e169c25c814a848719ec9674217a84a45f461e80510156052c2b491810cb220120b2cc3d0cb5018e13b826880a3085c0eb80630e4a0634055826f22fa50940288921000a0594231421783ae018c392818d04de45f4a12800505da0596342824280c700140eb80ad014a091c9448165042e018c53c834d0d4e05942cf81d7042e09a4433814b1161090e1fa84eb09ea139a031c16514ae018a10bc165000a167c03185db0cf611b40eb824726d602ac028826907b246e42da8a5705be085c21d41658b3e001403185db03ae091c9b580a5015a02ac028826902ca19ec23691b907b216d40bc821782b6063c0d386ba82f300a40fd82b282cb018c0eb8269044e176c123936b2512029405680ab00a2085c0b29351041a246402c844d108d05960318227014a075c1239289015a085c134859f000a176c122824308da1a8c0b281790296324c5778424848f12fc0eb826903df3a0c45841d781560072031c0ab003a097c03184bd00c601441fd80ad04be02940c6936b03ae167c2f285bb206a154494481ef08220b8c34a82472312092a123c005019e1134433826883af045c08c841080c701441fd80ad04be075c2cf80a5000a15449f585e5048e10041fa89e700c6063c0d3844b0f9d075e0eb822284df1cf4500425f80a245f42a8918107f622c2125c85906a20aa2124c7170e2221bc2f242478e2e1c4443c89f4829702b41e84051800a1db430e87030e4640ac25f814b0eda187400287030e4614f481585dd0bae178c02885790c724a94200824705ca09946fc84ef061a46c41228952848f178c1a880050e061db42f185d70bba014431c810d0eaa1874391853d11d9014630e800508da4d4c028414b8eda18740028703031a1c8a05ec3ab01821c241324063835a056c031405186a6091c3a9863f26d618ec0288015031606140a587b704c9014661e863926d614f431e863f002a09a4a6c825703160614967867b264e08dc11780510f9a02f2123c76d250e196c2ee82470a7a196c3b680050bae12c412589550491092e3b680050cb6091c29e85d7254a1efa124c76d000a1efc4f2832d0d1a0342123c65b0eda00143c441e58b2a079211cc39f056108ae1a6864f06a5081e3a68753282221449b540cd841e0332101c20308b630ba101c01514ba2b6c611846b09e107de18789da836306c44be41b98eda167c38786130caa23744fa4193a16a42dc21190b281b7005406d416390d210ca0acc6130c321ad20abc33f076905065a9845b08ba2d5400a8a36827317d4664412b80220392093c4a72631009604c86268027004c012812a823f0eac42c407b80f60042082c9b3247503ee112801081f31d54181888e81e309dc2ba40e988da0ce473b40df802a00aa06bd351157e0832046c89f05d9014602880d681072fd46e98c1280c326b4502402180da46cc2e8400f8042005401f800500c2023411392b3280a003c06f894f1166189c050818d023e05ec082400f811a5014959822700420184002803f001e253c45981cd0142) (ReplayFast.packedGroup 6 0x934116800f05520b7c0f5834c8553096412e80c9018a0aa4127424d8192096412e80c5049a093c12c80c9055306b41e1424d8192096412e89e1018a206c3cb824f018e07ae126811f808222c2025c25904ba03243cb8fad00da03840258f2704c23c6a036c5950b1e4272025c25904ba27842b880e1019203140d381ad06520ce4036804b202a0aa440d82371b9a0d1c166406d84ba0ca401780c501920384063825903d60364036811f0ef10ce60708261005e09644f08571019203140d381ad01b219443be89a11b9a419c80482a911ae08da194d09d04c241b20f5c20f19323cf208fc77304b2097406487971162047c8478831026b0fc4842411f84b203243cb826108a9021e38d8e0c810b0ca409a8b1880df047c0438e31010a01bc0f583ab0b0a0d42043c0871ca6047e1fd8084810f01bc2e5831d03d608bc08f4085810e02120ecc1d909ee18fc02f86028663135c2f44327819e111a026c4b51dbd009e19380268043013401040998bca02642c84295852a005413d42ab8162536405a41ab8a7a14ec34241a5835606940d98737060246bc155432f810e11c2154c2a923f10a26002828881bb1c6c06e41578386055a00dc0870695003600d800c8647016448843218ee201ee00a807a829b00140f5806f0eda053218fc01714810c568bb88aa83b7076c1cc4007841e001a187c0390e51004e0098368801b003453a430d8af22612184c1db10a5025e12882550cc6025a13cc3cb08b61c1a133c37b08b6113c5ca41638bc22a8a05dc00f069101ee3e083ad01760c242fb8267012601ec0b1800f230608da0b1c2671a2e0c2418680450f8202ec1338c950126236c03d92b30ad6167420192cd03a6511c13c8a1d02c60e8213cc56704164e2448184eb06a62c9485680cd1cbd058e389854111ea26f205dc7c1061a075c93780bb062a14f43f7816311da220a0b1c0c9039a076c3a680b904f2058c09f898a81770c3418480bb061d0c56064830d039a0c240ed9411192a23ac142430f839a076c64a88eb2822360a05dc1d724de0c242fb918301760c340eb87ef0a7a03249378309192a029c47893c9236e48141a88270861b099c31343098b46099c68b42f581921202178c0050c3e185c00e93e9114a02ac0548ab311ba01143f442d9819215ea0b9c5a502e50b264d9801c857b00e49aa4275a47e320c2268745081901760f5806f268a016402e88f084bf1db42f182748433005430e80b50a7a1864309876d04be18ec10c425f8eda495210dc4b71446368c4fc4219800a1a8c12f4211a29a23e491141b587f609920d4c03f096e12ec0598095074104ae18a841b082d03060c68724817b12dc3334087817a396c04380c11c76124c0d48c4b1c91021e6f380bd1cb603040438e2d035206340608e3b006e04ac9ac87b1106a1a6c37b8a1e835303040438e3b017a04ac6f380371cb638b4726849926b21ec441a869b0dfe38ca095c20f00220d7a060c211018202f4037874b0e860fec25d92bf025608640088e571cb6365c729818d04361944726871d1c661bfc60d412b842206d40d4812a843303043a99249296a211a108c3fb00de07ac2c240c18ea61d0c33085e300de07ac1d5840107f60d4413240bd817a0af4060821900de0eac71880111bce394c6cb8915063e16cc40c40c185c62b2205ec2bd075620043a583a90e860eb420083fb018202f41088551105a38c47098e2d1c660d5c17a42bd8182297c03742b7a57e00aa159ccd3002a29c2157c5710ace007400a86208553032409542a7872e0a9c6598c3306ee329a153c6f71b6a0e141c88c9a84f709ec532844f14c109ee229845d18c107d6289851d182d0436222827b088d030e0618f011fba3f644068faa818718446cf8f3110e6407205dc9b3016f003c11b4045821a037402289b3002a245c00780b70132187ca08800506a20fc425d83531e260d3c48480c30e7102de4d9810d122e50149598045002a164445980b712b226cc48b800f002a02ec1a883531e26075679e8e22816f26cca0292b3122e00543f7810d001e0374a088005008a022c74e94b50b4a073405b835106a600fc78993891e7a07548138d24821b0374a0880451366005408689172566501411b80cd09d207d474e94b5039a02dc01f82ef03da2f5c5658bd517a2119c2378bd283eb0054711410d808a03344d9823701ba187c00280152566043439c81f51c450436a0880152826298a022c0dd021a028c05482a704ce504491080050c2e09644d98015256646bc154820f0bb62acc116826d041a1f6402282af05631a3c22d88c0855f26cc06c8fb729063c62154c9b30b3a00541fa800707aa388a153c17b000a26cc00a809907e6245ca02800f103a1ce42de835106a6521c43b41f5819629a2086c0dd03ea1cf439d8743002a1fbc8bd859d1a2e0434002808b1366003c8c1859109d20fec69192b3280a142c8d788b3280a001400a822d041a0c5c3f984c701ee098c1b081d483eb167400a80dd230615f4153410d802a1e1206ec10d01ba07d40f5806f0e261c6400a822714fd07d606e859d0e261c640868525000a14f400a81f50fde022c00a91830b3a4f9469192cd041a23e417382bd058507d638c80dd0b3a04340f5806f0e26149400285371366005439c9035015207d49598267014646bc13687d907ea)) (q (ReplayFast.packedGroup 6 0xc22035d133000a0d4c1a681c10ce22464529863480b3016409e909880b310ac216907880ab075c0a588b0808702340c68059014e01540218a3a80b3010c1774055808601643b6808d0a7a14ec060806b0e26178c117823700aa02740ce408d8e4a023412f805881830304a0880c100b2033c09886e122a504c606080430102033c3b6889d00b2001410c892703f204c427540cf819e030602c80c10eda495a060c0c1089204660538846818314ec741897708d1025e0d38acf050901ae2f1816480b7029c533404380b6010c03582ed00b20d1c053809702960104060815306f9025e03580a700b2010c04b80cf0a7a015c61e82ed0a760d1c2ab88b1296a3a0c20c82690af2229a067c0a7019d025e021806b05da01641a380a70916030404b40cf80ae1c9204bc043012e0bb2060c14b008249ac8a588a6812f0cd4a18406b80b6010c053814e80b7016c02c8219014e0ada02dc76d00b200140b285df0e3d010e06080a700561694021814b00b2029c0028dcb043204643f7828b0ff9016602c81b3019e016c053801a80b3016c0678059014e00fc0c381a90451017e13e83b480b7016c0678059014e004419981c914ba2edc56d806b06a63c6202dc0590676016402d81c9014e017c04b92bf1ffa29bc22e8cbe812f017c287817b28220ec400880cf00b2016c37b816f06a63edc8318f6120a6213c4c7905b192a1f04251886b050a46ec100405f80b2017c29e835320b9017e06780a7073e004402c805b03924afc04b805f286226ea02fd2bf0a761c643428487070a1fbc1a9805e812f4afc04b405b80b2029c02d814f83922482067c05906a6020204bc1c904810236053805680b723f40b24059814e016402080ad007e0bb4177802b0e4a06ac592850f284a0c741eb81ef04b9016602c80a700b6033c176808d0a7a062c0a782b70eda029c61e826f0f9605941b3836300a2025c453414f80b2016c06782ed011a029c0a7831d0a7a07cc134814b00a202940d5850f000a26941db820503c20d720f9d26b03bf0974533408d819e0bb402d8059014e1c94046814f829e054e19087ef114d023630e876d073e0232067c05b014e048415b80c080b7016405382ef031a045c06082e723be1c843b6805680b300140ef824700b60bbc047818d133a05ec02c869480b7091c0ef808f034e06b4053800500b6063408b82dd0cde05ec06781f280b7091c0ef808f034e06b400282ed031e0a6429d853d0052016c0a9424783be023c0d981a7035a029c020803f05da063c1778303035614ec29e82ef09d600aca7184151161077e12381df007e0bba0efc00503be091c0ae834f06f214f413843798286279c09084ea869f06dc0c382ee848f001412381d7014a02b439284ad076d091e053834f0182091c015434f85da0d3c18083b70e4a029c00280570eda24d4381872083bf029c09f83b70e4a075c2814105892227a4a1340a7839a04140e680a70156005421389b3052a0394959800f000a16040ef82c3022e3a2c1bc871b23ce09e4176833583562c920efc0ab002a1fbc14a8b151366073415a8389066a414c7dc81df1c460a742d1871b25161ac2213c1051a51017e31f805f19c20992212c4a50bd10dde2cf837708d90cc6252833088470054012427f803a09fa210c4b917990dee8c1897f0bae1db43ed865506f5106e02292be882700440e68412882f23ec3c740d187ea0fec06380d086130c241a84413802a189c208c00f01c91036014847d11910e3e5a6838f1461102e352869f0af50fe61fc801509d642b413c43f9991a005422d8c8e87e719b436842fd88221db41dc424ba0ae418478c905f1f6e194412542f19c3a00bc17e4133846204cc11b41e7835a079c73c8579115101be03782f0817701bc05d41a580de069204bc06f012d07de03781f687d701bc9ca422980de08a205bc06f016d06e603781b8849301bc12440e980de03a207cc06f01f1026e037809a836301bc0d843e380de0faa179c06f05e506be03781ae824701bc09141f380de07ca1edc06f14fd0f66037862a87a301bc4a143cb80de282a1e3c06f1179060e0378182877301bc4f243b780de23c21dac06f13f90ebe0378998875b01bc4e743ab80de22021d4c06f08250e9e0378838826301bc098407380de01ca1d1c06f13210e66037896c872f01bc459439580de16fa1c8c06f11110e1e0378886870b01bc442438380de220a1c0c06f10f50dee037867c86ef01bc43c436b80de3a721b4c06f10dd0d9e037867e86c701bc432436180de2172105c06f0ea906de03781b6840303341b08265002a140c1b38e1b099a082c104863f1db602cc01f80cd20a60d8c213898f04020bba1b3c0150eda1864309905306c6263c0498c950f8209dc97886e909b10d8e066894d14910d864cd807b20a6263c5e2845b178d0d7e037885086bb2c9450a43578e8a1bb2197c32f00210d2e1a194a2869305fc1614341803a48f219cc69f0d4a11b2194c01d04d10aa63b69286849b04dc3b593da8283309c61685270a2205047778c2a847f00742bb41e183c23cf20f5c65d108d078e03788d083c3083c00840038fba1f7c3dd87b103c607842ae8003047d043664587970219031e31e8c8b13ed03163288bc680975364a6d400f80de096406380e10192031400a825d13c2093c3cb804b0aa2) (q (ReplayFast.packedGroup 6 0xbac1b384fe81c3061c2f1831d067600441fd826510b204841fa811d0b7a045c29684eb028623a40b081b6819f0734945800504c5032625a80da818b040c06840c3802a0d02060c07b244102be284812f0ffe1baa053d0151e4e084c7e3409f8e7e1d341c39182813b14a4607409b84d20f8c17640978432386a046c003016901fe16a90e080d700bc77b404d835202ba021c64700862cd41bf8be280870e2c1ba400f85be003c2cf8042801f0b7c007867b03ba1b941a9816305be010e4d9804c801f0b7c021867b0d62003c25c871700b1013616683a48087003c0268722801f003c0d182df0cf6077438a870f00f60ab41b882ff01f2179c07183a4801f005416f867b03ba01fc00787150e1e01ec03583c7034a0c0c17f897305e6082c8f18043036e03841d2404385fe01ec00a81dd035a03fc1d7808d28f2152c312400f8cf60b7c00789d5075e0c0437481b706ca010c046c66b0021010e072800f8086032c00780e704d1003e065829504b2097400782df0136275203fc2f5019210e2021c2df0cf6010a035c1dd0bde032c0d8405f803e0a8c12b40559df6030a021c4b90d61004e00284f68007010c001801306a6004402f805506761f147db905300d6167c1fd807f0cf61a7440e82fd03b2099203fd3270f8613a47b082d5040501ae830840520be1974062405f80060044021801300aa0014035805f0676383c100406b80060d4c009c0a7000a010c001801300be1a9c95f870f00221a9434f805509d60adc100885924461b1c0a6835e80bf1c3c38a81b907b5004e00180430d4e01540538005002606346f982e109d6453442c87c514ce087c3e940138006015402f801325124dac053806b0f8a09740b4834500fe1db4230856080d70fb4830842d20b9017e00983b125124dac00180430d4e015405382df06a2017c8c2807f050613ac0d0839f0709017e02182df0026279c944800306a20c6c967936b0d4e1a9402a80a70eda443481a801100be097467680d3108d017e22c89030475004e00180430d4e015405387170e22062c0c2850300260b7c1a88827082e0ed2009c1850316010c388871700061a9c275801300d6488c363805e80d7010c25f800310b23da2009c0430d4e015427582e50e221c5c352869f014e13840a1820b0182229a001c043019e000c0098187007e12f411440138006027c021801300aa029c03581f1011a08641658920811b168c35881f10cf219ec04e406b8006025c946809f0086004c38d8055014e0c74035867b0d3a330c046406b8b4601ac10c86b080d7168c38a892100d60c343124003812e010c009871b00aa029c35392bf0006279c01587150b461a7c353800505ca229c35a85710be20844275400380861a9c04f8055056a033c04b928d02de061c0c085b505c606dc55d8002819f010c009871b00aa029c0d9801b0761000e10786f7032a2e4c81c90531f6e000c1ce409f8086004c2d18055014e001404f803f26aa033c281839f003602cc0d9814501d213943a6874f089a184c42340cf8086027c00980a700aa00fc9aa85a3000a006c05980cf01d31c3c38a83a70416086436e88a0819f06cc002874d125e184c35d409f8086004c2d1871b00aa029c1d8809f27ca04e435d409f812e4a3402180130e2a015405380050432178c1cf92bf019e027c36e8660819f004c30985e30432010c38d89e70b4600140ac892f0d6210eca538679198601ac39583fe813f0d3457789fa812f010c00985a30e1e1c5402a80050f8232542fb92cf0cf610dc07481f90312389c117407fa50a236202dd0511f8e0b147b84013814e004c02d8a8b00fe117c69d405b802601fc0538a888027025c03f804300261a9c053805b260a09cc2308343066e2bda000c001105d025e02180130d4e0cf402dc09700b6010c00986a7019e0154053825d0f8a024c0d4834d07620704396409780fe046202dc05b00ff027c1544013813e0aa403f8013022a033c04f80a7027a025c0358920812f0ec402192a500aa029c1668edf050a169c96a89eb020a246a046c06b011a101c613407f80fe024c12e407f84ba045403f805500864a9412a407f819e027c02a8043251a4a141f48093254a094c04b8cbb15de1f12009c043019e004c2d380588027010c08a814100260d3418380cf00fe0fc402c407f8d6219e40cb401382820454009823100fe4aa429040138086167c358834d0cea00fc0094141819e04f6521805882633dc424d9098822b045402dc05500b5045606780430d4a027c02a80a7022a3b7c17192cf04ba0ec467686ba822b033c944809f00aa029c12e87c50e6625e4a2b931e819f027c02187170e22082c29e850f00aa029c0c5818d030a0e7c08a83b9026200e43f6926b011e09740fb80ce826308dc5688230822b0a0408a809f014e0154a5a80b30072077c741810d08920fd40994115808614ec8c984bf1161030602a8043000a4fbc2fd8e77048615b204fc09f026215ac08a80550c924fbc94680a7000a010c06082388263001402185ef0cf60456002804300aa19249f780c126d60974287818d019f07c404640c18d3e1a942f7409f8e7e1d34021936b0a7612fc1d488b0813b01ac0a0808d85d201ae04f82c1022a3d0202ac04303ae020402a8269015a3a0c6498cc3230a01ac35282e305be0ec448c88670816) (ReplayFast.packedGroup 6 0x24406e80810e3613ac1e58073025226cca6784eb13660fc4045937681230074047408b84d6022c1fc408f8006009c38d80b5008a106c4d989030e3602d402281d3279a106c2c181d3279a07b428782711375022e481858280c726cc04583dd2939015e06e84ea8063005438d871320560232013c7190e261c6c37b836900ae0fec81586550c261f6c200837b0cca0d9c78c905520c6416c7ef80310926009a02bc71b00ae000c38c871306d247a403180c101ba172c302808f0122037404940918c0a172c06e8063018221d4047c129011e3d844ae80910c66043c1fc409380de511a047c129161a3d82031c5cb0e361814316806300ae02e406e808e812319b4424408f8cda04a47b08b0d10922572031c59d00a24f92030cfc7058e4142000c00122a9017e0f6821480bb00dc5274033806a00cc782404795de0d347b04041803a05ca017c3fd00520fec11b83fb00821974010823f005d010601483fb046e008401483fb050d00be1f8802100520fec20281228043011c014804108420fec1f880b70042000c017825900ba0cec125405d8e4a12cc3f4402f880a02dc00a8ee9291e388a010c02907f610140208421016e011c00a80d907e2017403082d320c203e47e3909d210a3c9c017802080bb00a41fd8041084202dc023801507e209644ab824a808f0054014804108420fec1f885a501d2106c2a4832512e2290c2028e22805301042108029053a017425994052566011c2a380ab00bd011e014804108420a741a980410052017402386e7000612cc88685692566108414e801507f60fc405c83d523120d4428690d51e260784711405d80520104210805d00c6011c020842100520a7418e83fb07e24acc04784a3012205b454a40918ea200547fd8554811f14242838747012a0f544494063808e01042108029053a02ac0b0940500bf104c1f58294808f00a41f883fb0082108414e80470522017402f80f50156104c14a405f802a2a54711405d88361c92023c4b31b9e000c29f402980ba039c00283fb008208c402f8047016202cc001801d00c612ec014888b0762030c3b7808f02c20462047c2690082108464981911e66026c1d185c50d9100a603184bb0946010402380b3003a02c41fd80e70462017400283f104d20ec404781a3045600a2047c9e7076221a407181ea80530d34097802880c7017c275404780be024c19484eb00ba025404884a30a0e12ec2458063011e024c00f83fb01ce08c41078041084202d40b78003039203b402382ed0322045c09582d31c36133418f412b839204ac7e48efd1f7205d47a0412ba7523d8c7ae825b04f5045e20f908881db3db484d90971f8642442c580ec80c70fec073805f0122045c04a801f046201740208421068e2af417f81cf09d6370400180a509460f0c2318507054e011c835405f80be025400f83fb000a010427492bf048a07aa02fc041016600741fd805d084219740588003025613f202ec0e7000a01041fd83f10966443479082310ace15a402e84eb027602c405980290952000c0c5818504d20edc29f806304ee11f413a820d00be246209dc005003e025419381ea825f0bfc09d411787023aa4491406383c606dc0318390813b07d404e8c1081cf0fec09e92bf0cba44342b480e7025e0104210835106a6045c47082b8822f06040c3801b0c82045c0db886304d20d54416413d81ce04bc020842107f60fc425d84b3079a0ec4002835111c2078445d88a9141104be073812f097612cc4f3412f87f6443495f85670cba4c3c15c41239412270c4cd411d97ba305c2978c0482330fc425183cd25b622a417c4049871e012208ac0030c4d0416001815481ff072c0aa40e9802a106c41540e7808202d4058801d29b1038e645864a81c3023431340ad8e2a082a04bd22303fa0842042c0ad002f021400b80e1012e000c18e80e301d2039a07cd0a10d9e4272074c015045e0bbc173830b0035039e18e82a720e241b436782d108cd038e0af809701c20c7400b8d990cba499411781fd0f82234a04bc0150c11021600b865d063a025c07180e1002e000c2d184cd1c3610dc042897701ae08ba042c015012e289c04284570d1d025e04b80e702420c74170940681cf038400b831d045e07ec11b8097002a001400182e50eba0a641858039033e048c32e89d309720e8204bc0e1002e000c32e86af012e4b12071c639002e000c07186290cb9038e00b85a30cb902b600a801d0159038618e801710b203840718d990631038e18e80e1002209940568233000605cc00a81b3092e0442070c0170cba005400e831d002a038400b8f790022000c512817313860442070c01501ce0c7442c833b01c245341728e2905cd0386056885913e60cea056c65d002f178c18e833b002e2164070801107f609942de8015000a02b43ae82e50de20a64a6c802900ba016200bc5e3067621641f680170e8e18fc31c865527ee094412e40178bc60c741f6833b10b200441fd82650b7a038c104801701d20a5c127825d0b3a195c47c40e98bc60c7419d80e105c9038e2f18011063a21641fd82650b7a038c39e86c12246197c3b385e3002a035408840e38bc6005407180e792ee0442072c5bd0b3a23e2071c5e310b20fec19d80e306c24fdc67688b081c7178c008831d067603841fd82650b7a001439d85ff06ee)))) (q (q (ReplayFast.packedGroup 6 0x8400a80450c4d008600a80730042006400393e8804300543f784eb000e018c7118019000e033200cc019004a01140128049008e001c00c828f13660a7400a80211e263cf420d94311391008600a80210b2226cc00c829d005228fc012804700f60a3c27582dd1afa3b1c1044049804a011c00c828f017203744768382808f26cc00c80c28053000c01240219366008406f4019800e26cc00c80050052037c95f83d100f900a60178019002a04e438d82070b461894014807b001e1c3c1b680030e2a001c4d9840301d20d1c18290e2805300a400a82a1074d00a600285a3000e26cc00a87ef027227b40ea4019802a189c00a8076800f001c2ce89b3002a006414e83fb013100661fd80070846011c00382df0d120ad400285cb136601ec00a80d901721c54001870f07b21a9c34f91d500520da411387390d6e00647dc8f1b20124afc7df82bf0792419200ccb8f0092194c00c83f2808f001400a800700a2267c023800f069a01ec8ea80031366501405d86170bea0c14017946880a3001c4d9829d008f0d4c003c015000e011c028803122f60204a08804502a2021c001841b00f60054094830503da29440b88992810f0054023917b00a200c4040841b21c5020600a804700a200c400387150102081c1dc408180a200c40018015008e45ec00280070b3a26cc03d869d13da074c966894f0102059c182408181020a241e790e2810310ec04582c280a31224023c0070b3a0054023808100a21cf41cc80a9266e02ac0a88a9f05850206023859d002a428a028c047002a01443b7838680a3011c00a80be808f00c430b8047012e0202023c9b300f64acc8d780a3015200c430b8051000a001c2ce80150e7e50442db85e70d462f348c3867904da04a4057804715de1e440c9895d08b61b0a040c9b300f64acc8d780a3015200c430b8051000a096400380c10052011420d8a9f02520e3404085db02c60a4c13680d7011d020683587af043a010a003c007006202e404380510c2e025c01482ef05ce03dc0404097800a1cf42dc837702f5021e0038031010e16e404b86a70d3e001440492bf0741025e0038087006205ea043c087000e02e401480970bb6030404e820d0006011451f82ee813b025c00380b900520a7a04bc087002a0fec42c917b135d021e00a8785010e001c04b873d013a050c05bc04509d502760038317008a0a6400193cd05dd025e2ed8087000e00c42ce800514f9021e00380b90b3a005438a86a70e1e0f6c04b84ea800f0054313859d136601ec00a8259010e02a405180ab055e4acc310933710560a942f9850b07f647a4003822d013a383424580f501fa296a04ec2ef05ce1fa408d80ea810f00540438a13015628f2037c9a3230d01a650984b711c100660be866d00d236ac29185310d862e2c00c93fd04d24afc06f806e803314c42878523158602e400a8bab00321f9c42b809d0e4a1a2436a91ce813b14c42918ac3067e00545d5860501822d7431988490b9a473a034c17d1b56148c329402381b6000c08e80230a1e036c05b8529013a10b45698bf30ebe01a447786f31da24fdc5018351142d008e28780db004602dc294809d17e61d7c09681010e621b6c7688ed308ca30345f98a550d2e2b4c3f381372415040605b8529025a2f545f9802314aa071c21687e110aa140205bc42f004700540118c1708b6306a011c09d023a036c2878529002a304c3ad8ad3047a05845f9802300d302dc03487e70fca204c420810525f61b7c38286890fc22f54090802f098d008e0e6818f0156048401140db824a143c06d81010a622704602810f13361b9c05a861d0fa5043e56981bb136605a405b8bf315a6005437383150fce204c08292b30a110416232847325de3032080cb3d01b714ac06d801508ba28d206dc45b167d033e22e845b149200545e340bb844e17844bd406b831a01ac0178058814300bc201406b814201ac15b40a1897a12ec06d8187031a4a2c00280a103521304090834d06a6294c42340a1824212f4002818d030202ac06780a1065e0e5c09f80ba81db04048e88558818f178c063409b8e760d5a026c567009901ae055809a806f00dc035409f8caa027a062c5e3018901a60e1834a80331da40ab400d80320032004c069001103ae0ee817881d315e40d74085800a2a42026c57314d100f602682c907ee043401e80e8809b0214194804c810b03ac01e803b003a04140429355135d03ae015803d897600f2074c0110056295c191857481cf168c3bd862881870a741a840b7982a02dc22e8a58816f005422d8c188167209441187930f3205240cc8176802f000c00b8626816310040da40ad8b4e3b7a04dc0150229024e9ae899515ee0cdc59640918bae13fa047c015286209e2043c4b5010d022e7b18f7d059e0aec7e64081808a4f32024c049169901ce2be856f0c4900a638780ac804b00544d980290049015e00a82b0806326cc06e8031000a1c6438980570c2e187c04584eb257e241c039874f0796020448194e309f60cec07582348117037402b83f509d6020603d80dd0e26247430f8617006200141e58d4915dd015e06e801500621c6438980570b3a0da404f84eb04220ac202bc0dd257e26cc20180150fde037400180050e36511c0f6805709ba018c1d582c280631c4c38c80270062023c30b861f000a) (q (ReplayFast.packedGroup 6 0x1a2418e8015004a00c4020845b158a01340df852b16222c843b580ed165901060188025001a01440268041002a116c69a40418082010c2958007063a374a028c041004a001c4d9800d053a010c18e801508b635049c9824d1af21a9c2334043802a116c5d84041806200944d98007001a0a743448021063a0054021845b00fa01341e980411745010e3b181c5006200944d98007001a0a74344831d0a56156407688250166215c08486d30086013600389b300420a741ee807c8087003422d8007002a331c1a386bc80831d8c26a4031800e26cc006802100520f4c00a8b15004a0a74344831d09d20efc3b184d508b624ea012c00713660034010829d063a005470f803d09d60f741338b15077e09e40dd88170a4e0092006c007001a00644d9802116e610ac0178966804f001c00c89b300610036011800d0086005401380070032116c3068d2520dd003600a802708b6005471180cb0152009c079804d0082001c00c8bf315a62cf460b876902fe2f5405c8151001a09a43008c9306721b9c2e981db2486271a020c015004e001c00c845b0c162fcc59e839320dd00f64d98402800f26cc00380210141001e00389b307cd00c6a0292b308220dac14a4007800e005401789571ed100a64d980a0803712e4056401780421974009c0170b46004a00bc02f003a0064018801720aa000c31485f5136d004e00e80130062005c245802f0036005400c85dd0806033401e805e802700bc018801d0036005400c8041002617742018051007a083c00b88cf00bd004e00e80310006133470d8019000a019ca4d80130052178c058836111da27ba014c01d0052010401780310036005400c8403020e00f400b88ce80830074018800301cd00a600e801b002a18f44e180c50cc21db402080530805006e00e801900aa00a41fb83f104ca015c70d89d3235a137c4738015020e006c592405787ee0fc49d8826480530fdc00e80551c360f7c1f883f50032015c512802901aa1d2202bc01907cd00a600c83f104ca0fd400e8015144a448466d84051d1a0b4401440558c3a00540464053a96a47da028c0110805013e842804f202901260108230808f162489681e4808b132498e4043819e2f12019c0331e9100c600a81fe803300bc00c402b85be1aba00ec007003900a6525845d17a9009e2b080230105009608580b280430fd41fd8401004e009401588b1004200c41ea940505221d342fc84f909ce010c01485e1053a3da4a1080450126116c19e40458d6a015a014c02707f6009401583f500620a440228537096e122c20083d50e9a501445884f909ce010c95983eb0042255c7b4835306a20ad41768069057e0a5c014832a808b009c1fd8025080200c41fa83d50e9a501401588b1052213e4273804325661cfc1f58434808712d4275403187f6009c012802b11620fd464580310b3e12d402186b10d5e19ec001891904d202d2021c3fb004e009401588b1004200c402185db07ea00142cf81e7096a322c0228e7b1232077c45884b5008a39ec48c8268808b000c05a837304d1010e25a859f049201ba018c3fb07ea009c012802b1162008402180310782322c20082690392038c649892113361e6c8d88028808704340ef403187ea0fec0138025000a00ac45885e103ce176c1e08021191609a41b9814e8057031400380fe804b01640038024804f0fec01388f300b1009e1fd8027000e22c41d9802707f6001c458913304ba0a52013c3fb08020014015859d003209fc00e809f01fe178c2eb865704ca019c10580311c360d9c360802705ce0cb2018c01d013e167400285d700ce195c10585e300321f6c21b89ef01ca0c4405a801b05d602140b782a700a500ae42383fb1162514c8c485790ad2464c1e085e30cbe04447b480c9020e066c4d44029936210ac053402580b20e8400e80c522f500862ee85d70bc60fd4068889b239600940d98351117646e41348020804b178c7bc80c68043008400a80b4804301ac2f1835306a20fd42ee8003004a040c01083f507f6000c0028091052a472c4e1840f0762032429f402585360bb43e486a11f1100862f1801504b2097401292d51cee18fc462802910d61e8401080f111c1008612e8259004a001401080908053097412c80251cee4b5431f80150cbe42f405a402584b209743008015023e49aa010c0050bc615cc2bc856b25aa39dc89b809b035a0dbc41f854e803300ac003c02f0042001c4d980150806009400280ab0032383438a870f0c2e0e5439c833909d644ec48383e50a964acc0894019804a008400a802f000e26cc00c80050806168c03d84e907a21dbc41594af266e08dc4f685f30a2e085a012c021002a00bc00389b30806168c31385910fde01cc1d38139000627b426e92cd07dd00860038019004226cc11b8015019a388a010c015004a20ac2a480210032001c4d982370052010c0188045000e26cc1ee825900320364275885909160152022c0150b4a0c944f64043800e26cc00a948f064a100a018c019004200944d98007046e00542a483e10032001c01489b30c0a02aca0281e10152028c2a58313117e0a8c1ac81ed05f500a600389b300f60054069832510b6100a012c025003200c4a088d65016d00964d980210c2e075c00c8031000e01ec9598045083646248d78237019a28f402190e28043) (ReplayFast.packedGroup 5 0x8e00d8f2700d63f1c2cc868900363c9c00483f7210a0eec008820f03a200ec2e585b1004603e483080fb0a8a4144030866907fa41f417b86cd0ee61ea42498499009e424c84c80470812423a011c01b1e4e004410783f7210a3f1c011909307fa41f498d84930aa5008e00d8f270012004410783f7210a3f1c01d8127056a362c037401b804201945b98009000e014c11b80232131002602f800920fa3dc401a8f2700ce01a47e38b07112a367c02280272142122c0988495000602943bd90931dce22c2004c0351f8e0fec5b9806d213a3dc4793802d0012207c3d587b30f5a1dcc3bf87751b3604d2004cfc700123dc416d805b00364282004cf71006a3c9c83081471f8e0b3c010909d00da0d6c038804b0f4a0024842816f07e2011601a8f2720fa0094022403588023dc41fe907d006a3f1c03187f5077a016424a809500ba088c84940639f8e4274008820f1ee21fe43da8063103d01be1fe907c80d7100484e406984b2009e83e802700be01163d987f70f561dcc7b8886d240e12548498331084a011484240679ee23f1c02f8e1d00c70b54837405f8042427201fc2d720dd00167458004800f01ac01f800680bb09a402f4057a0aa0ff478c40138026015a025c22105e1011e27c8089090615e426d8ee71432060c05e40378442376493d8046801f003c00c804a8067017401b8032800f001c155405f800e47da02bc00701c1001600284c080ab0014206404b800e012a029c0070435014600382bc809b001c2764049800a0c3a021c00709f901060038920807b001c1e04031800e266a014c00502b9009e003839e804b001c0774015800e2ac2007c007016900364238007800e07340558026800f00f4014800d0082001c1a389b300420a7400c8015009a4acc0188025001e46dc54b9114804b0034014804d0062001c0208347004a008400c8075222900c6003800d00820d1c0188025002a03646b18d73175634ec14682b2808300a4065848b004a001c4d9800d053a083c00c8015069a0ad435486a70d42001445489ed00820e6c8ce8ee91fce1b3486f40419366008416c81328053008401493b113660124006403d800e26cc0068021053a005470f803d09d60f7469480250082001400a80071366003414e80211c3e00f427583dd04ce09e4298803102160efc1f2831d0a661d94a1e81bd1aea0a5468e800f015222d48db4041802a001c4d9800d053a008470f803d09d60f7413382790a620efc01880250d1211443b0938b19de0d1c1a48d28806300945948025002a2c544d98007001a008405083dd163e1ae4587866d053a1a2418e8b08804b26cc003800d053a))) (q (ReplayFast.packedGroup 3 0x2c29c802b004e00547b9807f1fe10066004801307fa0144580907c801310ac0048013803a004a000c019001200bc0b58019001210ac00c8009005e008c0198031006a006c00c80090ca2164c18e81e90f5a1dd42158f1d1c72259c01b855b0f161d642d785ad20ca1be437e8000806b006401780090856008c7b282d520c900c60178019001210ac83d4017802e0ac2006c017001900b600b8030804f005c0204015802e010c02086930029008e00c80068037098483240098012006c7938fc70022083c011848b097641f43668fc70012008c25e803f2141008e01190a100363c9c004931720fa1074847803d00b1) (q (ReplayFast.packedGroup 2 0xe41fb801100f2000c0d3800d0092111c225801f004a1d3439f874703160eb44eb805509d5000e00480650006015c00c801100f2004c1fb83fd001a0124012815b1162013400b800505320f142d040038032004403c8009002600e41fe8225001e5364001800704d200a40c7800d12a222c46b08c9310ce) (ReplayFast.packedGroup 0 0x30042000400284050059001600082368007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34581 : (runProg 6 (evenMask 217) (s34581,get4 s34581 0) p34581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h70 h76 h82 h88 h94 h96 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R Z7293 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z961,Z4692,Z961,Z961⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5290 u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2745 113),(R Z6218 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3982,(R (R Z7535 u24 24) u88 88),(R u100 Z186 100)⟩,⟨(R Z1177 u88 88),Z4842,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,(R Z5417 u124 124),Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z6490,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z7793,(R u65 Z450 65)⟩,⟨Z1370,(R Z4988 u76 76),Z1370,Z1370⟩,⟨Z2331,(R Z5649 u112 112),Z2331,Z2331⟩,⟨Z3197,(R Z6752 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u70 Z702 70),Z4424,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1507,Z5135,Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z5903,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7343 u94 94),(R u65 Z29 65)⟩,⟨Z986,(R Z4733 u76 76),Z986,Z986⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5328,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z2800 u102 102),Z6318,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4036 u112 112),(R (R Z7566 u24 24) u88 88),(R u70 Z275 70)⟩,⟨Z1271,(R Z4890 u112 112),Z1271,Z1271⟩,⟨(R u108 Z2163 108),(R Z5528 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3001,Z6546,Z3001,Z3001⟩⟩,⟨⟨Z504,Z4242,Z504,Z504⟩,⟨Z1396,(R Z5044 u76 76),Z1396,Z1396⟩,⟨Z2358,(R Z5704 u112 112),Z2358,Z2358⟩,⟨(R Z3226 u94 94),(R (R Z6800 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4482,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z5990,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7162,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3823,(R (R Z7403 u24 24) u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1051,Z4761,Z1051,Z1051⟩,⟨Z2019,(R Z5352 u96 96),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z6366 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4076 u76 76),Z7644,(R u15 Z314 15)⟩,⟨Z1294,(R Z4916 u76 76),Z1294,Z1294⟩,⟨Z2180,Z5569,Z2180,Z2180⟩,⟨(R u127 Z3057 127),Z6594,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4300 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,Z5072,Z1412,Z1412⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5750 u96 96) u124 124),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4526 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5202,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7510 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1094,Z4791,Z1094,Z1094⟩,⟨(R u40 Z2050 40),(R Z5393 u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6406 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u70 Z380 70),Z4124,(R Z7696 u94 94),(R u70 Z380 70)⟩,⟨Z1324,(R (R Z4941 u76 76) u96 96),Z1324,Z1324⟩,⟨(R u108 Z2225 108),(R Z5594 u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3140 63),Z6691,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4366,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,Z5103,Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z5853 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z885,Z4640,Z885,Z885⟩,⟨(R u100 Z1798 100),(R Z5245 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2689 100),Z6166,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3613,(R (R Z7238 u82 82) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z9 1)⟩,⟨Z966,Z4706,Z966,Z966⟩,⟨(R u38 Z1874 38),(R Z5296 u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2761 38),(R Z6226 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3996,(R (R Z7540 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1235,(R Z4852 u96 96),Z1235,Z1235⟩,⟨Z2135,(R Z5484 u112 112),Z2135,Z2135⟩,⟨Z2965,(R Z6499 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z471,Z4180,Z7851,Z471⟩,⟨Z1377,(R (R Z5000 u76 76) u124 124),Z1377,Z1377⟩,⟨Z2344,(R Z5658 u96 96),Z2344,Z2344⟩,⟨Z3201,(R Z6761 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z710,Z4444,Z710,Z710⟩,⟨Z1511,(R Z5141 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2542 49),Z5947,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7117,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7356,(R u65 Z34 65)⟩,⟨Z1006,(R (R Z4740 u76 76) u96 96),Z1006,Z1006⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5334,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2804 u102 102),Z6342,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4044 u124 124),Z7593,(R u70 Z285 70)⟩,⟨Z1280,Z4897,Z1280,Z1280⟩,⟨Z2168,(R Z5534 u96 96),Z2168,Z2168⟩,⟨Z3011,Z6558,Z3011,Z3011⟩⟩,⟨⟨(R Z508 u76 76),Z4258,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1400,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1400,Z1400⟩,⟨(R u38 Z2362 38),(R Z5729 u96 96),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3232 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4490,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u82 82),Z5998,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3467,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R (R Z7410 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1058,Z4768,Z1058,Z1058⟩,⟨(R Z2027 u104 104),(R Z5359 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z6378 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4096 u76 76),Z7650,(R u79 Z334 79)⟩,⟨Z1298,(R Z4921 u76 76),Z1298,Z1298⟩,⟨Z2189,(R Z5575 u124 124),Z2189,Z2189⟩,⟨(R Z3068 u124 124),Z6618,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4310,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z5077 u96 96),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2401,(R Z5824 u112 112),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z7043 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4540 u96 96) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1729 38),(R Z5206 u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2645,(R Z6127 u94 94),Z2645,Z2645⟩,⟨Z3553,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z147,Z3878,(R (R (R Z7514 u24 24) u88 88) u94 94),Z147⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4814,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2089,(R Z5399 u112 112),Z2089,Z2089⟩,⟨(R u49 Z2921 49),Z6426,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4134,(R Z7719 u94 94),(R u1 Z411 1)⟩,⟨(R Z1337 u94 94),(R Z4951 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z5604 u96 96) u112 112),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3154 127),Z6702,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4392,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,(R Z5111 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z5860 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z889,Z4656,Z889,Z889⟩,⟨Z1808,(R Z5254 u112 112),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R (R Z7247 u82 82) u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R (R Z7316 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z972,(R (R Z4714 u112 112) u124 124),Z972,Z972⟩,⟨Z1912,Z5306,Z1912,Z1912⟩,⟨Z2775,Z6255,Z2775,Z2775⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4008 u96 96),(R (R Z7553 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1257,(R Z4858 u96 96),Z1257,Z1257⟩,⟨Z2143,(R (R Z5504 u112 112) u124 124),Z2143,Z2143⟩,⟨Z2977,(R Z6522 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z480,Z4188,Z480,Z480⟩,⟨Z1387,(R (R Z5009 u76 76) u96 96),Z1387,Z1387⟩,⟨Z2349,(R Z5662 u96 96),Z2349,Z2349⟩,⟨Z3209,(R Z6768 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z726 15),(R Z4454 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,(R Z5147 u96 96),Z1515,Z1515⟩,⟨(R u49 Z2546 49),(R Z5962 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7124 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,Z7375,(R u1 Z39 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4749 u76 76) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,(R Z5338 u124 124),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z6354 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4056 u76 76),Z7631,(R (R u70 Z295 70) u102 102)⟩,⟨Z1286,(R Z4901 u124 124),Z1286,Z1286⟩,⟨Z2172,(R (R Z5540 u96 96) u124 124),Z2172,Z2172⟩,⟨(R Z3015 u124 124),Z6566,(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨Z512,(R Z4272 u96 96),Z512,Z512⟩,⟨Z1404,Z5059,Z1404,Z1404⟩,⟨(R u38 Z2366 38),(R Z5737 u96 96),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3237 63),Z6819,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4500 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R Z5190 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6018,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R Z7185 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R (R Z7499 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1071,Z4776,Z1071,Z1071⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5365 u96 96),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u40 Z2871 40),(R (R Z6388 u24 24) u88 88),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4106 u76 76) u112 112),Z7675,(R u79 Z343 79)⟩,⟨Z1303,(R Z4929 u76 76),Z1303,Z1303⟩,⟨(R Z2211 u44 44),Z5580,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3092 u44 44),Z6626,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,Z4344,Z618,Z618⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5083,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5833 u112 112) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7050 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4548 u96 96) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5224 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2671 u36 36),Z6135,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3575,(R Z7219 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3882,(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z166 u36 36)⟩,⟨Z1148,(R Z4822 u112 112),Z1148,Z1148⟩,⟨Z2109,Z5407,Z2109,Z2109⟩,⟨(R u49 Z2930 49),Z6446,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4142,Z7744,(R u1 Z426 1)⟩,⟨Z1341,(R (R Z4968 u76 76) u96 96),Z1341,Z1341⟩,⟨Z2314,Z5629,Z2314,Z2314⟩,⟨(R u127 Z3165 127),(R Z6731 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z677,(R Z4406 u112 112),Z677,Z677⟩,⟨(R Z1497 u94 94),Z5115,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z5868 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7093 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z935,Z4664,Z935,Z935⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5261 u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2727 113),(R Z6194 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z7256 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7324,(R u65 Z25 65)⟩,⟨Z979,(R Z4722 u124 124),Z979,Z979⟩,⟨(R Z1922 u102 102),(R Z5310 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6302,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),Z4026,(R (R Z7562 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1264,(R Z4881 u124 124),Z1264,Z1264⟩,⟨Z2153,Z5520,Z2153,Z2153⟩,⟨Z2989,Z6534,Z2989,Z2989⟩⟩,⟨⟨Z492,(R Z4212 u96 96),Z492,Z492⟩,⟨Z1392,(R (R Z5034 u76 76) u124 124),Z1392,Z1392⟩,⟨(R u38 Z2353 38),Z5692,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3217,(R (R Z6794 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z731 15),(R Z4464 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1519,Z5173,Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3794,(R (R Z7399 u24 24) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1023,Z4754,Z1023,Z1023⟩,⟨Z1989,Z5347,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z6361 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R Z4068 u76 76),(R Z7640 u94 94),(R (R u70 Z299 70) u102 102)⟩,⟨Z1290,(R Z4906 u76 76),Z1290,Z1290⟩,⟨(R u108 Z2176 108),Z5563,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4290,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,Z5066,Z1408,Z1408⟩,⟨Z2381,(R (R Z5745 u96 96) u124 124),Z2381,Z2381⟩,⟨(R u63 Z3247 63),(R Z6835 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5195,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6026,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R Z7504 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1076,(R Z4782 u124 124),Z1076,Z1076⟩,⟨(R u40 Z2040 40),(R (R Z5369 u96 96) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2906 u104 104),(R (R Z6395 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z353,(R (R Z4116 u76 76) u124 124),Z7684,Z353⟩,⟨Z1307,(R Z4936 u76 76),Z1307,Z1307⟩,⟨(R u108 Z2218 108),(R Z5584 u124 124),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),Z6663,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4354 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1453,Z5087,Z1453,Z1453⟩,⟨(R Z2477 u44 44),(R Z5843 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),Z7062,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4632,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),Z5234,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2680,Z6158,Z2680,Z2680⟩,⟨Z3591,(R Z7228 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3922,(R (R Z7527 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1168,(R Z4827 u96 96),Z1168,Z1168⟩,⟨Z2119,(R Z5412 u112 112),Z2119,Z2119⟩,⟨(R u113 Z2946 113),Z6470,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,Z7765,(R u65 Z441 65)⟩,⟨Z1363,(R (R Z4977 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2326,Z5640,Z2326,Z2326⟩,⟨Z3186,Z6747,Z3186,Z3186⟩⟩,⟨⟨Z694,(R Z4416 u124 124),Z694,Z694⟩,⟨Z1503,(R Z5127 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R Z5872 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7104,Z3351,Z3351⟩⟩,⟨⟨Z950,(R Z4678 u112 112),Z950,Z950⟩,⟨(R u100 Z1854 100),(R Z5267 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2738 113),(R Z6202 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7288 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7299,(R u1 Z4 1)⟩,⟨Z963,(R Z4694 u112 112),Z963,Z963⟩,⟨(R (R u100 Z1867 100) u104 104),Z5292,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2750,(R Z6219 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u76 76),Z3986,(R (R Z7536 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R Z1179 u88 88),(R Z4845 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,Z5447,Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R Z6494 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4174 u112 112),Z7804,(R u65 Z452 65)⟩,⟨Z1371,(R (R Z4989 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2338,(R Z5650 u124 124),Z2338,Z2338⟩,⟨Z3198,(R (R Z6753 u82 82) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z704,(R Z4426 u96 96),Z704,Z704⟩,⟨Z1508,(R Z5136 u124 124),Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R Z5911 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3366,Z7114,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7344 u94 94),(R u65 Z30 65)⟩,⟨Z990,(R Z4734 u76 76),Z990,Z990⟩,⟨(R u38 Z1929 38),(R Z5329 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2801,Z6326,Z2801,Z2801⟩⟩,⟨⟨(R u70 Z276 70),Z4038,(R Z7567 u94 94),(R u70 Z276 70)⟩,⟨Z1273,Z4891,Z1273,Z1273⟩,⟨(R u108 Z2164 108),Z5529,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3008,Z6547,Z3008,Z3008⟩⟩,⟨⟨Z505,(R Z4248 u124 124),Z505,Z505⟩,⟨Z1397,(R (R Z5047 u76 76) u112 112),Z1397,Z1397⟩,⟨(R u38 Z2359 38),Z5706,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3227 u94 94),(R (R Z6802 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4484,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5180,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z5991,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,Z7168,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R (R Z7407 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1052,(R Z4764 u112 112),Z1052,Z1052⟩,⟨Z2022,Z5355,Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R Z6370 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4078 u76 76) u96 96),Z7646,(R u15 Z320 15)⟩,⟨Z1295,(R (R Z4917 u76 76) u112 112),Z1295,Z1295⟩,⟨Z2181,(R Z5570 u124 124),Z2181,Z2181⟩,⟨(R u127 Z3061 127),Z6595,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4302,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,Z5074,Z1413,Z1413⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5751 u96 96),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7040 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4528 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5203,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6118,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R (R Z7511 u24 24) u88 88),Z139⟩,⟨(R (R Z1099 u6 6) u24 24),Z4792,(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5394,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6410,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u70 Z390 70),Z4126,(R Z7708 u94 94),(R u70 Z390 70)⟩,⟨Z1330,(R Z4944 u76 76),Z1330,Z1330⟩,⟨Z2229,(R Z5600 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z6694,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4374,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,(R Z5104 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R Z5857 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z886,(R Z4644 u124 124),Z886,Z886⟩,⟨(R u100 Z1799 100),(R Z5247 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2692 100),(R Z6174 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3614,(R (R Z7244 u82 82) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z7310 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z967,Z4708,Z967,Z967⟩,⟨(R u38 Z1879 38),Z5297,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2767 38),(R Z6227 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3998,(R (R Z7542 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z4855 u96 96) u112 112),Z1236,Z1236⟩,⟨Z2136,(R Z5486 u124 124),Z2136,Z2136⟩,⟨Z2966,(R Z6503 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z472,(R Z4182 u124 124),Z472,Z472⟩,⟨Z1381,(R (R Z5004 u76 76) u96 96),Z1381,Z1381⟩,⟨Z2345,(R (R Z5659 u96 96) u112 112),Z2345,Z2345⟩,⟨Z3202,(R Z6763 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u70 Z712 70),Z4448,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1512,(R (R Z5144 u96 96) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z5951,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7119 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7361,Z35⟩,⟨Z1016,(R Z4744 u76 76),Z1016,Z1016⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5335,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2805 u102 102),Z6346,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u70 Z287 70),Z4046,Z7601,(R u70 Z287 70)⟩,⟨Z1282,(R Z4898 u112 112),Z1282,Z1282⟩,⟨Z2169,(R Z5535 u96 96),Z2169,Z2169⟩,⟨(R Z3012 u124 124),Z6559,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4262,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1401,(R (R Z5053 u76 76) u112 112),Z1401,Z1401⟩,⟨(R u38 Z2363 38),(R (R Z5730 u96 96) u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3233 63),Z6814,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5187 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6006,Z2594,Z2594⟩,⟨Z3488,(R Z7176 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R (R Z7489 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1063,Z4770,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5360,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R (R Z6379 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),(R Z4098 u76 76),Z7651,(R u79 Z335 79)⟩,⟨Z1299,(R Z4923 u76 76),Z1299,Z1299⟩,⟨Z2203,Z5576,Z2203,Z2203⟩,⟨Z3073,Z6619,Z3073,Z3073⟩⟩,⟨⟨(R Z589 u44 44),Z4322,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5080,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5825,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7044 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4542 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),Z5207,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z6130,Z2647,Z2647⟩,⟨Z3557,(R Z7215 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z158,Z3879,(R (R (R Z7518 u24 24) u88 88) u94 94),Z158⟩,⟨Z1129,(R Z4815 u96 96),Z1129,Z1129⟩,⟨Z2104,Z5400,Z2104,Z2104⟩,⟨(R u49 Z2926 49),Z6434,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4136,(R Z7727 u94 94),(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),(R Z4952 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R Z5605 u96 96),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124)⟩,⟨(R u127 Z3162 127),Z6703,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4396,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1494 u94 94),Z5112,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5863 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z917,(R Z4658 u112 112),Z917,Z917⟩,⟨Z1809,(R Z5256 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6182 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7253 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7317 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z973,(R (R Z4716 u112 112) u124 124),Z973,Z973⟩,⟨(R Z1918 u102 102),(R Z5307 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,(R (R Z6294 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4018,(R (R Z7555 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1259,Z4876,Z1259,Z1259⟩,⟨Z2144,Z5509,Z2144,Z2144⟩,⟨Z2978,(R Z6523 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z483,Z4190,Z483,Z483⟩,⟨Z1388,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1388,Z1388⟩,⟨(R u38 Z2350 38),(R Z5685 u124 124),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3211,Z6776,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),(R Z4456 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,(R Z5168 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z5963 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7127 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7376,(R u1 Z43 1)⟩,⟨(R Z1020 u82 82),(R Z4750 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u40 Z1978 40),Z5339,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2815 63),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4058 u76 76),(R Z7633 u94 94),(R (R u70 Z296 70) u102 102)⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨(R u108 Z2173 108),(R Z5541 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3016,Z6570,Z3016,Z3016⟩⟩,⟨⟨(R u15 Z513 15),Z4282,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1405,Z5061,Z1405,Z1405⟩,⟨Z2367,(R (R Z5739 u96 96) u112 112),Z2367,Z2367⟩,⟨(R u63 Z3239 63),Z6826,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4502,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),Z5191,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6019,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u65 Z116 65)⟩,⟨Z1072,Z4777,Z1072,Z1072⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5366 u96 96),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z2881 u24 24),(R (R Z6390 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4108 u76 76) u112 112),Z7676,(R u79 Z344 79)⟩,⟨Z1304,(R (R Z4933 u76 76) u112 112),Z1304,Z1304⟩,⟨(R Z2212 u44 44),(R Z5581 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z6658,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5084 u112 112),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5834 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7052 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4550 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,Z5229,Z1765,Z1765⟩,⟨(R Z2672 u36 36),Z6138,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3578,(R Z7224 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3885,(R (R Z7522 u24 24) u88 88),(R Z167 u36 36)⟩,⟨(R Z1153 u24 24),Z4823,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2110,(R Z5408 u112 112),Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z6450 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4144,Z7755,(R u65 Z434 65)⟩,⟨Z1343,(R Z4971 u76 76),Z1343,Z1343⟩,⟨Z2316,(R Z5630 u124 124),Z2316,Z2316⟩,⟨(R u127 Z3166 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z683,(R Z4408 u112 112),Z683,Z683⟩,⟨Z1499,Z5121,Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R Z7094 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z940,(R Z4668 u124 124),Z940,Z940⟩,⟨(R u100 Z1847 100),(R (R Z5264 u96 96) u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2731 113),(R Z6195 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z7261 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7332 u94 94),(R u65 Z26 65)⟩,⟨Z980,(R Z4724 u124 124),Z980,Z980⟩,⟨Z1923,Z5311,Z1923,Z1923⟩,⟨Z2792,(R Z6306 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z237 65),Z4028,(R (R Z7563 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1265,(R Z4885 u112 112),Z1265,Z1265⟩,⟨Z2154,(R Z5521 u96 96),Z2154,Z2154⟩,⟨Z2990,Z6535,Z2990,Z2990⟩⟩,⟨⟨Z495,Z4234,Z495,Z495⟩,⟨Z1393,(R (R Z5038 u76 76) u112 112),Z1393,Z1393⟩,⟨Z2354,(R Z5694 u112 112),Z2354,Z2354⟩,⟨Z3220,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z734 15),Z4466,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1520,(R Z5174 u112 112),Z1520,Z1520⟩,⟨(R u49 Z2551 49),Z5978,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,Z7144,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z63 65)⟩,⟨Z1025,Z4755,Z1025,Z1025⟩,⟨Z1990,(R Z5348 u112 112),Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,(R Z4070 u76 76),(R Z7641 u94 94),Z300⟩,⟨Z1291,(R Z4908 u76 76),Z1291,Z1291⟩,⟨(R u108 Z2177 108),(R Z5564 u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3025 63),Z6586,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4294,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,Z5068,Z1409,Z1409⟩,⟨Z2384,(R (R Z5747 u96 96) u112 112),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z6836 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4512,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5196,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6102 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R (R Z7506 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1081,Z4783,Z1081,Z1081⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5370 u96 96),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z2907 u88 88),(R (R Z6398 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4118 u76 76),(R Z7689 u94 94),(R u40 Z360 40)⟩,⟨Z1308,(R Z4938 u76 76),Z1308,Z1308⟩,⟨(R u108 Z2219 108),(R Z5586 u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,Z6666,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4356 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1455,Z5088,Z1455,Z1455⟩,⟨(R u49 Z2509 49),(R Z5847 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4634 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),Z5235,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),Z6159,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3595,(R Z7232 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z179,(R Z3974 u76 76),(R (R Z7528 u24 24) u88 88),Z179⟩,⟨Z1171,(R Z4834 u112 112),Z1171,Z1171⟩,⟨Z2121,(R (R Z5413 u112 112) u124 124),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6478,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,Z7766,(R u65 Z446 65)⟩,⟨Z1364,(R (R Z4980 u76 76) u96 96),Z1364,Z1364⟩,⟨Z2328,(R Z5643 u112 112),Z2328,Z2328⟩,⟨Z3194,(R Z6748 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u6 6),Z4418,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1504,Z5130,Z1504,Z1504⟩,⟨(R u113 Z2535 113),(R Z5887 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7106,Z3352,Z3352⟩⟩,⟨⟨Z951,(R Z4680 u112 112),Z951,Z951⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5285,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2739 113),(R Z6203 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7290 u82 82),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R (R Z7307 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z964,(R Z4696 u112 112),Z964,Z964⟩,⟨Z1871,(R Z5294 u112 112),Z1871,Z1871⟩,⟨Z2753,(R Z6222 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3990,(R (R Z7537 u24 24) u88 88),Z194⟩,⟨(R Z1180 u88 88),Z4848,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,(R Z5457 u96 96),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R Z6495 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R Z4176 u112 112),Z7814,Z455⟩,⟨Z1375,(R (R Z4991 u76 76) u96 96),Z1375,Z1375⟩,⟨Z2342,(R Z5655 u96 96),Z2342,Z2342⟩,⟨Z3199,(R Z6754 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u70 Z706 70),(R Z4428 u96 96),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1509,Z5137,Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z5919,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7115,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7349 u94 94),(R u65 Z31 65)⟩,⟨Z1004,(R Z4737 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1930 38),Z5332,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2802 u102 102),Z6327,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u70 Z281 70),Z4040,Z7577,(R u70 Z281 70)⟩,⟨Z1274,Z4893,Z1274,Z1274⟩,⟨(R u108 Z2165 108),(R Z5530 u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3009,Z6554,Z3009,Z3009⟩⟩,⟨⟨(R Z506 u76 76),Z4250,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1398,(R Z5050 u76 76),Z1398,Z1398⟩,⟨Z2360,(R Z5707 u124 124),Z2360,Z2360⟩,⟨(R Z3228 u94 94),(R (R Z6803 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4486,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5183 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z5994,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7169,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7408 u24 24) u88 88),Z88⟩,⟨Z1053,(R Z4766 u124 124),Z1053,Z1053⟩,⟨(R Z2024 u104 104),Z5356,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6371 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4080 u76 76) u96 96),Z7648,(R u79 Z328 79)⟩,⟨Z1296,(R Z4918 u76 76),Z1296,Z1296⟩,⟨Z2182,Z5571,Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z6598,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4304,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,Z5075,Z1414,Z1414⟩,⟨(R Z2399 u102 102),(R Z5819 u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7041 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4534 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5204 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6125 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3533,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R (R Z7512 u24 24) u88 88) u94 94),Z141⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4795 u112 112),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2083,(R Z5395 u124 124),Z2083,Z2083⟩,⟨Z2912,Z6411,Z2912,Z2912⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4130,(R Z7710 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4948 u76 76) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2235,(R Z5601 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3152 127),Z6695,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4378 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,Z5108,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R (R Z5858 u112 112) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z887,Z4648,Z887,Z887⟩,⟨(R u100 Z1800 100),Z5250,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2695 u124 124),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3615,(R (R Z7245 u82 82) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R (R Z7311 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z969,(R Z4710 u112 112),Z969,Z969⟩,⟨(R u38 Z1881 38),(R Z5299 u112 112),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u38 Z2769 38),(R Z6230 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z218 u6 6),Z4002,(R (R Z7543 u24 24) u88 88),(R Z218 u6 6)⟩,⟨Z1248,(R Z4856 u96 96),Z1248,Z1248⟩,⟨Z2141,(R Z5490 u112 112),Z2141,Z2141⟩,⟨Z2968,(R Z6511 u94 94),Z2968,Z2968⟩⟩,⟨⟨Z475,(R Z4184 u124 124),Z475,Z475⟩,⟨Z1382,(R (R Z5005 u76 76) u96 96),Z1382,Z1382⟩,⟨Z2347,(R Z5660 u96 96),Z2347,Z2347⟩,⟨Z3203,(R (R Z6765 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z715 70),Z4450,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1513,(R Z5145 u96 96),Z1513,Z1513⟩,⟨(R u49 Z2544 49),Z5958,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7120 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,Z7371,(R u1 Z37 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4747 u76 76) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5336 u112 112),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2806,(R (R Z6350 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z290 70),(R Z4050 u76 76),Z7604,(R u70 Z290 70)⟩,⟨Z1283,(R (R Z4899 u112 112) u124 124),Z1283,Z1283⟩,⟨Z2170,(R (R Z5538 u96 96) u112 112),Z2170,Z2170⟩,⟨(R Z3013 u124 124),Z6562,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z510,Z4266,Z510,Z510⟩,⟨Z1402,(R (R Z5054 u76 76) u124 124),Z1402,Z1402⟩,⟨Z2364,(R Z5731 u96 96),Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z6817,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4496,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5188 u112 112) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6007,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,(R (R Z7177 u82 82) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u1 Z92 1)⟩,⟨Z1069,Z4772,Z1069,Z1069⟩,⟨Z2029,(R Z5361 u124 124),Z2029,Z2029⟩,⟨Z2859,(R (R Z6386 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),(R Z4100 u76 76),Z7663,(R u79 Z340 79)⟩,⟨Z1301,(R Z4924 u76 76),Z1301,Z1301⟩,⟨Z2204,(R Z5577 u112 112),Z2204,Z2204⟩,⟨Z3082,Z6622,Z3082,Z3082⟩⟩,⟨⟨(R Z590 u44 44),(R Z4326 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5081,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5828 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7045 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4544 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1752 100),Z5222,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,Z6131,Z2665,Z2665⟩,⟨Z3559,(R (R Z7216 u82 82) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3880,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z164 u36 36)⟩,⟨Z1141,Z4818,Z1141,Z1141⟩,⟨Z2107,Z5402,Z2107,Z2107⟩,⟨(R u49 Z2927 49),Z6438,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R Z7728 u94 94),(R u1 Z415 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4962 u76 76) u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2301,(R (R Z5606 u96 96) u124 124),Z2301,Z2301⟩,⟨(R u127 Z3163 127),Z6706,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4402,Z669,Z669⟩,⟨(R Z1495 u94 94),(R Z5113 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z5864 u112 112) u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z922,(R Z4660 u112 112),Z922,Z922⟩,⟨Z1810,Z5257,Z1810,Z1810⟩,⟨(R u49 Z2718 49),(R Z6186 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7254 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z7318 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z974,(R Z4718 u112 112),Z974,Z974⟩,⟨(R Z1919 u102 102),(R (R Z5308 u112 112) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2783,(R (R Z6295 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4020,(R (R Z7556 u24 24) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1260,(R Z4879 u112 112),Z1260,Z1260⟩,⟨Z2145,(R Z5510 u96 96),Z2145,Z2145⟩,⟨Z2981,(R Z6527 u94 94),Z2981,Z2981⟩⟩,⟨⟨Z484,Z4208,Z484,Z484⟩,⟨Z1389,(R (R Z5032 u76 76) u112 112),Z1389,Z1389⟩,⟨Z2351,(R Z5689 u112 112),Z2351,Z2351⟩,⟨Z3214,(R (R Z6779 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),Z4458,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1517,Z5169,Z1517,Z1517⟩,⟨(R u49 Z2548 49),Z5970,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,Z7131,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7387,(R u1 Z44 1)⟩,⟨(R Z1021 u88 88),Z4751,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 Z1983 40),(R Z5341 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2821 63),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R Z4060 u76 76),(R Z7635 u94 94),(R (R u70 Z297 70) u102 102)⟩,⟨Z1288,(R Z4903 u124 124),Z1288,Z1288⟩,⟨(R u108 Z2174 108),Z5559,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3017 u124 124),Z6571,(R Z3017 u124 124),(R Z3017 u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4284,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,(R Z5062 u96 96),Z1406,Z1406⟩,⟨(R u38 Z2368 38),(R Z5740 u96 96),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3242 63),(R Z6831 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4506 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),(R Z5192 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6022,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R (R Z7502 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1074,(R Z4780 u112 112),Z1074,Z1074⟩,⟨(R u40 Z2038 40),(R Z5367 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2886,(R (R Z6391 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),(R Z4110 u76 76),Z7677,(R u79 Z346 79)⟩,⟨Z1305,(R Z4934 u76 76),Z1305,Z1305⟩,⟨(R Z2214 u44 44),(R (R Z5582 u112 112) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),Z6659,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4350,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5085,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5835 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4624,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5231 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),Z6147,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3579,(R Z7226 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z173,Z3886,(R (R Z7523 u24 24) u88 88),Z173⟩,⟨(R Z1154 u24 24),(R Z4824 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2115,Z5409,Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6454,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4146 u96 96),Z7758,(R u65 Z437 65)⟩,⟨Z1355,(R (R Z4975 u76 76) u112 112),Z1355,Z1355⟩,⟨Z2318,Z5631,Z2318,Z2318⟩,⟨Z3175,Z6735,Z3175,Z3175⟩⟩,⟨⟨Z690,Z4410,Z690,Z690⟩,⟨Z1501,(R Z5123 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R Z5870 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7096 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z948,Z4672,Z948,Z948⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5265 u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2732 113),(R Z6198 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R Z7264 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,Z7333,(R u65 Z27 65)⟩,⟨Z984,(R Z4730 u124 124),Z984,Z984⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5312 u124 124),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2794,Z6310,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z238 65),Z4032,(R (R Z7564 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1267,Z4886,Z1267,Z1267⟩,⟨Z2155,Z5525,Z2155,Z2155⟩,⟨Z2997,Z6538,Z2997,Z2997⟩⟩,⟨⟨Z502,(R Z4238 u112 112),Z502,Z502⟩,⟨Z1394,(R Z5039 u76 76),Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R Z5702 u112 112),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3224,(R (R Z6796 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z736 15),Z4468,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1525,Z5175,Z1525,Z1525⟩,⟨(R u113 Z2568 113),Z5982,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,Z7148,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R (R Z7401 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1045,Z4756,Z1045,Z1045⟩,⟨Z2015,(R Z5350 u124 124),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R (R Z6363 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4072 u76 76),(R Z7642 u94 94),(R u15 Z308 15)⟩,⟨Z1292,(R (R Z4910 u76 76) u96 96),Z1292,Z1292⟩,⟨(R u108 Z2178 108),Z5567,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4296,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5069 u112 112),Z1410,Z1410⟩,⟨Z2393,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2393,Z2393⟩,⟨(R u127 Z3249 127),(R Z6838 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4522 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5197 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6103 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R (R Z7508 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1083,Z4785,Z1083,Z1083⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z5371 u96 96) u124 124),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6399 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4120 u76 76),(R Z7693 u94 94),(R u40 Z371 40)⟩,⟨Z1317,(R Z4939 u76 76),Z1317,Z1317⟩,⟨(R u108 Z2223 108),Z5590,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),Z6667,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R Z5098 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R (R Z5848 u112 112) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4636 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5236 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2685 100),Z6162,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3598,(R Z7235 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3976 u76 76),(R (R Z7529 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z1174,(R Z4836 u124 124),Z1174,Z1174⟩,⟨Z2122,(R Z5414 u112 112),Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6482,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,Z7767,(R u65 Z447 65)⟩,⟨Z1366,(R Z4983 u76 76),Z1366,Z1366⟩,⟨Z2329,(R Z5647 u112 112),Z2329,Z2329⟩,⟨Z3195,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z696 u6 6),Z4420,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1505,Z5131,Z1505,Z1505⟩,⟨(R u113 Z2536 113),Z5895,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3355,(R Z7107 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z952,Z4684,Z952,Z952⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5288 u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2743 113),(R Z6210 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7291 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R (R Z7308 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z965,(R Z4704 u124 124),Z965,Z965⟩,⟨(R u38 Z1873 38),Z5295,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2756 38),(R Z6223 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3994,(R (R Z7538 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1181,(R Z4851 u96 96),Z1181,Z1181⟩,⟨Z2134,(R Z5463 u96 96),Z2134,Z2134⟩,⟨Z2961,(R Z6498 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z459,Z4178,Z7839,Z459⟩,⟨Z1376,(R (R Z4998 u76 76) u112 112),Z1376,Z1376⟩,⟨Z2343,(R Z5656 u96 96),Z2343,Z2343⟩,⟨Z3200,(R Z6760 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u70 Z708 70),Z4440,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1510,(R Z5140 u96 96),Z1510,Z1510⟩,⟨Z2541,Z5939,Z2541,Z2541⟩,⟨Z3397,Z7116,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7350 u94 94),(R u65 Z32 65)⟩,⟨Z1005,(R Z4738 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1932 38),Z5333,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2803 u102 102),Z6334,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4042 u124 124),(R Z7587 u94 94),(R u70 Z284 70)⟩,⟨Z1277,(R Z4894 u112 112),Z1277,Z1277⟩,⟨(R u108 Z2166 108),Z5531,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3010,Z6555,Z3010,Z3010⟩⟩,⟨⟨(R Z507 u76 76),Z4254,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1399,(R (R Z5051 u76 76) u112 112),Z1399,Z1399⟩,⟨Z2361,(R (R Z5728 u96 96) u112 112),Z2361,Z2361⟩,⟨(R Z3229 u94 94),(R (R Z6804 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4488,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5184,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z5995,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z7171,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R Z7409 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1057,Z4767,Z1057,Z1057⟩,⟨(R Z2025 u104 104),Z5358,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6372 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4092 u76 76),Z7649,(R u79 Z331 79)⟩,⟨Z1297,(R Z4920 u76 76),Z1297,Z1297⟩,⟨Z2187,Z5574,Z2187,Z2187⟩,⟨(R u127 Z3063 127),Z6615,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R Z4306 u124 124),Z579,Z579⟩,⟨Z1422,Z5076,Z1422,Z1422⟩,⟨(R (R Z2400 u102 102) u112 112),Z5820,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3254 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4538 u96 96) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,Z5205,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z6126 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3876,(R (R (R Z7513 u24 24) u88 88) u94 94),Z146⟩,⟨(R u70 Z1112 70),Z4796,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2084,Z5396,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6414,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4132,(R Z7711 u94 94),Z406⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4950 u76 76) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,(R Z5602 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6698,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4380 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,Z5110,Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z5859 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z888,Z4652,Z888,Z888⟩,⟨(R u100 Z1801 100),Z5251,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2700,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3616,(R (R Z7246 u82 82) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7312 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z970,(R Z4712 u112 112),Z970,Z970⟩,⟨Z1911,(R Z5303 u112 112),Z1911,Z1911⟩,⟨(R u38 Z2773 38),(R (R Z6238 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4006 u96 96),(R (R Z7544 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1256,(R (R Z4857 u96 96) u124 124),Z1256,Z1256⟩,⟨Z2142,Z5491,Z2142,Z2142⟩,⟨Z2976,(R Z6519 u94 94),Z2976,Z2976⟩⟩,⟨⟨Z478,Z4186,Z478,Z478⟩,⟨Z1383,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1383,Z1383⟩,⟨Z2348,(R (R Z5661 u96 96) u124 124),Z2348,Z2348⟩,⟨Z3208,Z6767,Z3208,Z3208⟩⟩,⟨⟨(R Z720 u94 94),Z4452,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1514,(R (R Z5146 u96 96) u124 124),Z1514,Z1514⟩,⟨(R u49 Z2545 49),Z5959,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7122 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,Z7373,(R u1 Z38 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4748 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1941 38),Z5337,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2808 63),(R (R Z6351 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4052 u76 76),Z7628,(R u70 Z294 70)⟩,⟨Z1285,(R Z4900 u112 112),Z1285,Z1285⟩,⟨Z2171,(R Z5539 u96 96),Z2171,Z2171⟩,⟨(R Z3014 u124 124),Z6563,(R Z3014 u124 124),(R Z3014 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4270 u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1403,Z5057,Z1403,Z1403⟩,⟨(R u38 Z2365 38),(R (R Z5734 u96 96) u112 112),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3235 63),(R Z6818 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4498 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R Z5189 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),Z6014,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,(R Z7180 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R (R Z7497 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1070,(R Z4773 u96 96),Z1070,Z1070⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5362,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u40 Z2865 40),(R (R Z6387 u24 24) u88 88),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4104 u76 76),Z7665,(R u79 Z341 79)⟩,⟨Z1302,(R (R Z4926 u76 76) u96 96),Z1302,Z1302⟩,⟨(R Z2210 u44 44),(R Z5579 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3086,Z6623,Z3086,Z3086⟩⟩,⟨⟨(R Z591 u44 44),Z4338,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1444 u76 76) u124 124),Z5082,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5832 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7049 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4546 u96 96) u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1753 100),Z5223,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2670 u36 36),Z6134,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3572,(R Z7218 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3881,(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z165 u36 36)⟩,⟨Z1142,Z4819,Z1142,Z1142⟩,⟨Z2108,(R Z5404 u112 112),Z2108,Z2108⟩,⟨(R u49 Z2929 49),Z6442,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4140,(R Z7729 u94 94),(R u1 Z420 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4966 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2302,(R Z5628 u112 112),Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z6710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨(R Z1496 u94 94),Z5114,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z5865 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7092 u24 24) u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z934,Z4662,Z934,Z934⟩,⟨Z1817,(R Z5260 u96 96),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7255 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7319 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z978,(R Z4720 u112 112),Z978,Z978⟩,⟨(R Z1920 u102 102),(R Z5309 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2788,Z6298,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z232 65),Z4024,(R (R Z7561 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1262,Z4880,Z1262,Z1262⟩,⟨Z2146,(R Z5519 u124 124),Z2146,Z2146⟩,⟨Z2984,(R Z6530 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z491,(R Z4210 u96 96),Z491,Z491⟩,⟨Z1390,(R Z5033 u76 76),Z1390,Z1390⟩,⟨Z2352,(R Z5691 u124 124),Z2352,Z2352⟩,⟨Z3215,(R Z6782 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R Z4462 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1518,Z5171,Z1518,Z1518⟩,⟨(R u49 Z2549 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7133,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R (R Z7398 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4752,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u40 Z1984 40),Z5344,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2826 63),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4064 u76 76),(R Z7639 u94 94),(R (R u70 Z298 70) u102 102)⟩,⟨Z1289,(R Z4905 u76 76),Z1289,Z1289⟩,⟨(R u108 Z2175 108),(R Z5562 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4288,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,Z5065,Z1407,Z1407⟩,⟨Z2380,(R (R Z5743 u96 96) u112 112),Z2380,Z2380⟩,⟨(R u63 Z3243 63),(R Z6833 u94 94),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4508 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,Z5194,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6023,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R Z7503 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1075,Z4781,Z1075,Z1075⟩,⟨(R u40 Z2039 40),(R Z5368 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2896,(R (R Z6394 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z349,(R (R Z4114 u76 76) u124 124),Z7683,Z349⟩,⟨Z1306,(R (R Z4935 u76 76) u124 124),Z1306,Z1306⟩,⟨(R u108 Z2217 108),(R Z5583 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z6662,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4352,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1452,(R Z5086 u124 124),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5839 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7058,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4628,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z5232,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2679 100),Z6154,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3589,(R (R Z7227 u82 82) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3902,(R (R Z7525 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨Z2116,Z5411,Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6458,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,Z7764,(R u65 Z440 65)⟩,⟨Z1356,(R Z4976 u76 76),Z1356,Z1356⟩,⟨Z2319,(R Z5634 u112 112),Z2319,Z2319⟩,⟨Z3177,Z6738,Z3177,Z3177⟩⟩,⟨⟨(R Z693 u6 6),(R Z4414 u124 124),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1502,Z5124,Z1502,Z1502⟩,⟨(R u113 Z2533 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩,⟨⟨Z949,Z4676,Z949,Z949⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5266 u96 96) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2733 113),(R Z6199 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R Z7271 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7340,(R u65 Z28 65)⟩,⟨Z985,(R Z4732 u124 124),Z985,Z985⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5323 u112 112),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2797,Z6314,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z239 65),(R Z4034 u112 112),(R (R Z7565 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1268,(R Z4887 u124 124),Z1268,Z1268⟩,⟨Z2156,Z5526,Z2156,Z2156⟩,⟨Z2998,Z6539,Z2998,Z2998⟩⟩,⟨⟨Z503,(R Z4240 u112 112),Z503,Z503⟩,⟨Z1395,(R (R Z5043 u76 76) u112 112),Z1395,Z1395⟩,⟨(R u38 Z2357 38),(R (R Z5703 u112 112) u124 124),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3225 u94 94),(R (R Z6798 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4470 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨(R u113 Z2569 113),(R Z5986 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,Z7159,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3813,(R (R Z7402 u24 24) u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,(R Z4757 u96 96),Z1048,Z1048⟩,⟨Z2016,Z5351,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R (R Z6364 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4074 u76 76),Z7643,(R u15 Z309 15)⟩,⟨Z1293,(R Z4915 u76 76),Z1293,Z1293⟩,⟨Z2179,(R Z5568 u112 112),Z2179,Z2179⟩,⟨(R u127 Z3056 127),Z6591,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4298 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,Z5070,Z1411,Z1411⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z5749 u96 96) u112 112),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),Z6880,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4524 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3522,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R (R Z7509 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1085,(R Z4788 u96 96),Z1085,Z1085⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5372 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6402,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4122,(R Z7695 u94 94),(R (R Z374 u6 6) u24 24)⟩,⟨Z1318,(R Z4940 u76 76),Z1318,Z1318⟩,⟨(R u108 Z2224 108),Z5591,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),Z6670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4364 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,Z5102,Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z5849 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z875,Z4638,Z875,Z875⟩,⟨(R u100 Z1797 100),(R Z5243 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2686,Z6163,Z2686,Z2686⟩,⟨Z3602,(R Z7237 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3980,(R (R Z7530 u24 24) u88 88),(R u100 Z183 100)⟩,⟨(R Z1176 u88 88),(R Z4838 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,Z5416,Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6486,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4170,Z7768,(R u65 Z449 65)⟩,⟨Z1369,(R (R Z4987 u76 76) u112 112),Z1369,Z1369⟩,⟨Z2330,(R (R Z5648 u112 112) u124 124),Z2330,Z2330⟩,⟨Z3196,(R Z6751 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z697 u6 6),Z4422,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1506,(R Z5134 u112 112),Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R (R Z5899 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z7108,Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z4688 u124 124),Z960,Z960⟩,⟨(R u100 Z1860 100),Z5289,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2744 113),(R Z6211 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R Z7292 u82 82),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34581 ok34581)
