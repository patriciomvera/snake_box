import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s38024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 7231952416195958210572) (lf 57349)) (node (lf 100616656707719) (lf 1008885487810871312) (lf 8707854092572713254962) (lf 100616656707719)) (node (lf 133604958691475) (lf 119855089664028) (lf 133604958691475) (lf 133604958691475)) (node (lf 17248952557) (lf 9150593980134220103758) (lf 17248952557) (lf 17248952557))) (node (node (lf 79791760605864921497911300) (lf 107212047859728) (lf 8117396136133673811988) (lf 79791760605864921497911300)) (node (lf 91277957943850287122169870) (lf 9150512881256066826256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410684874907) (lf 1008898683830009896) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 111057050353700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035244966473436872712) (lf 123158389325852) (lf 909828284765110308) (lf 10035244966473436872712)) (node (lf 3825541145) (lf 4832313368) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 100060658991158) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 16376389748) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 116559171977288) (lf 9003074050948594499626) (lf 6107144219)) (node (lf 1663051) (lf 927837185984806940) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 119852807848008) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506485) (lf 7231952413996934955016) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3260781) (lf 9002920912068589207564) (lf 1335435)) (node (lf 26940786663433) (lf 756683910557270032) (lf 9003056044246666379320) (lf 26940786663433)) (node (lf 64327135158293) (lf 819747495990444072) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 8265123247394833252438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 8707773011286746021908) (lf 5033517067)) (node (lf 1369155862660497448) (lf 1008885489690476560) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 51133398229021) (lf 963865983540740142) (lf 51133398229021) (lf 51133398229021)) (node (lf 138004951548122) (lf 111057050353712) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 14161191059) (lf 107213658619944) (lf 1098987168514752548) (lf 14161191059)) (node (lf 516143) (lf 136347495497752) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 9150512902146787754038) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 6567707497755597504520) (lf 3457297) (lf 3457297))) (node (node (lf 778273) (lf 10939760716) (lf 909834881834975280) (lf 778273)) (node (lf 8634058124478159274122) (lf 1080963973643681820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 1008923970718318664) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 115457848393736) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 891794094777729044) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 8043600150440423374864) (lf 9003074065242245660740) (lf 89464347826477860678565896)) (node (lf 121510330671253) (lf 1116985074618155048) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615636) (lf 882780300131205128) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9887580933094851559428) (lf 117658683621400) (lf 828753594659684388) (lf 9887580933094851559428)) (node (lf 7852154917) (lf 136347495137304) (lf 7852154917) (lf 7852154917)) (node (lf 123160135155924) (lf 1008901980485681198) (lf 123160135155924) (lf 123160135155924)) (node (lf 974959) (lf 1004413780731969604) (lf 974959) (lf 974959))) (node (node (lf 5704491029) (lf 1008901984982138926) (lf 1062977062656868388) (lf 5704491029)) (node (lf 97926681115941660810297348) (lf 1008922871206674456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 116553870278714) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 909801896485879816) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 1080987066810892384) (lf 14764703792) (lf 1826959)) (node (lf 16040714443) (lf 123151745351708) (lf 16040714443) (lf 16040714443)) (node (lf 13429788191944845590604) (lf 981897974504865868) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244363) (lf 8117234002149041668108) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 891794094777827348) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 981863889644355600) (lf 9003074068540780544074) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 1080956277062467624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 1062972117002059788) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 3892600860) (lf 107756703318052) (lf 13892722831)) (node (lf 135802102669491) (lf 95662612267032) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 981880384600621102) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 1004423676739420234) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 13086818362) (lf 8560199068592405823526) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 819747494782369820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 1080980466318344250) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 828737101985349640) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 954842291477086224) (lf 8707746006181656166450) (lf 417827)) (node (lf 16107962512) (lf 1117005965339246620) (lf 16107962512) (lf 16107962512)) (node (lf 16040911023) (lf 119855089664076) (lf 16040911023) (lf 16040911023)) (node (lf 3391829) (lf 8560036924712169029644) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 9002839847275296391180) (lf 155655)) (node (lf 127005875298439) (lf 6420223621556246741008) (lf 7453367412465659838520) (lf 127005875298439)) (node (lf 133605361344659) (lf 1117024657037197340) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 1117005965608026190) (lf 7852679251) (lf 7852679251))) (node (node (lf 756683911430455428) (lf 107212048007184) (lf 107762072190996) (lf 756683911430455428)) (node (lf 131403384971431) (lf 9150539902853831098384) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 819750793585803310) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 1826852) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731940489) (lf 136352529055772) (lf 1098979471933243428) (lf 9731940489)) (node (lf 12416639145) (lf 117653516009496) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 981884780365283382) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 630578717038575624) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 131948912115747) (lf 990889780730806320) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 1008901980485435420) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9150666052579048063144) (lf 8322121800) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 9002839845076273135624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 134149814779916) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 783705505100316688) (lf 8117477227315245695044) (lf 57727112241161)) (node (lf 64327135043605) (lf 8264961092519480180776) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566579) (lf 9150593984532266614870) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624254603) (lf 13086457880) (lf 9002956945263654748180) (lf 13624254603)) (node (lf 1466419) (lf 92361661317144) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 1116988373153038382) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619420) (lf 1826864) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161240211) (lf 1008898686447255592) (lf 1062960569982205988) (lf 14161240211)) (node (lf 1597507) (lf 117653516156952) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 8855392018564662329398) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 81372987424776) (lf 3408153) (lf 3408153))) (node (node (lf 188431) (lf 1080977171206242382) (lf 1062957271447273520) (lf 188431)) (node (lf 59929625469003) (lf 5100748828) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 1008926169741606984) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 134149546344456) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1044916484390027284) (lf 13221601413)) (node (lf 128105521160329) (lf 79169669513232) (lf 127556637229126) (lf 128105521160329)) (node (lf 990909030104334484) (lf 954855485617012776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 1004418174752014344) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797112474236461060) (lf 131948912074776) (lf 11140382756) (lf 9887797112474236461060)) (node (lf 7852204053) (lf 92362869375000) (lf 7852204053) (lf 7852204053)) (node (lf 15034196180) (lf 8265069182209072152622) (lf 15034196180) (lf 15034196180)) (node (lf 2105595) (lf 990899676537126980) (lf 2105595) (lf 2105595))) (node (node (lf 116558232961156) (lf 107214597996598) (lf 828753594659766310) (lf 116558232961156)) (node (lf 116561454579844) (lf 1117010363385823256) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577798375) (lf 136347495497786) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 1062924286098178056) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 1117024659922944112) (lf 1044956066809086000) (lf 2214830097)) (node (lf 16040714383) (lf 113254932774940) (lf 16040714383) (lf 16040714383)) (node (lf 131957302051044) (lf 981901273039798348) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359055) (lf 747674506507878412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 10939293754) (lf 1044916484390125588) (lf 13355901063)) (node (lf 15771984011) (lf 79173159288848) (lf 127558113624156) (lf 15771984011)) (node (lf 51133398278219) (lf 7896161319033439420456) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 801722103908155412) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 10939334684) (lf 393252) (lf 13892706439)) (node (lf 828762948696850582) (lf 1116988373152940056) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304993) (lf 9150666020136072118318) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 14966997074) (lf 8657969249) (lf 8657969249))) (node (node (lf 18143619751945) (lf 117660831105082) (lf 8560280133385698639910) (lf 18143619751945)) (node (lf 1035945575865442498) (lf 927833887449874460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500738601) (lf 1008926169741606970) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359023) (lf 990866690986606600) (lf 3359023) (lf 3359023))) (node (node (lf 2751766533) (lf 1116971880478343184) (lf 9002902918560800620594) (lf 2751766533)) (node (lf 50033618214931) (lf 1008922871206674460) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 1117024657037197388) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359063) (lf 882782497342357516) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 8560172032700990390284) (lf 1204357)) (node (lf 8486322021408760414342) (lf 756683907336044560) (lf 111063023042616) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 783718698031890472) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 8265123246295321624660) (lf 16846332147) (lf 16846332147))) (node (node (lf 92368641532038) (lf 963877532305375248) (lf 9002893894868871446548) (lf 92368641532038)) (node (lf 130853629149350) (lf 9150548910053085855760) (lf 130853629149350) (lf 130853629149350)) (node (lf 1810525) (lf 7896026214343152943150) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 14966636582) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1204243) (lf 819747502097350696) (lf 13153894436) (lf 1204243)) (node (lf 136351858475176) (lf 136347495383064) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990851) (lf 100063880216630) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 7231754255613330292744) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 8322088995) (lf 882806686598234160) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 100059450884124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621449384) (lf 1008919572671742024) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 8707745983091911983112) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 9003056020057410568204) (lf 2483101701)) (node (lf 31338833158153) (lf 8264925050528321617936) (lf 120959433146436) (lf 31338833158153)) (node (lf 12544308438262509764628) (lf 92363809046568) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131093) (lf 9150593986731289870426) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624369291) (lf 107214597963800) (lf 134150351650836) (lf 13624369291)) (node (lf 133053122240674) (lf 4832067608) (lf 133053122240674) (lf 133053122240674)) (node (lf 68725718556749) (lf 954858784151896110) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 1004410480989077554) (lf 1056891) (lf 1056891))) (node (node (lf 1677893651) (lf 1116999921246863400) (lf 1098993765584617508) (lf 1677893651)) (node (lf 680003) (lf 136347495530520) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 8855446061760190873654) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 9002677715489687502856) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 981901280086278228) (lf 990900775847247920) (lf 1319067)) (node (lf 51132458639373) (lf 131948912001052) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 1080987063388209224) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 9003074032256896827400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 6567788569145960087572) (lf 2617319431)) (node (lf 1044936279962468488) (lf 1008885487811117072) (lf 9003074066341757288518) (lf 1044936279962468488)) (node (lf 1098999269653250196) (lf 1080956277062434856) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 1044909887320743944) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 10939760664) (lf 1098969576328445988) (lf 1171471)) (node (lf 1499191) (lf 954855485616750616) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 8855392014166615818286) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 945864779774967878) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 954870335600754742) (lf 101166210285606) (lf 3691192343)) (node (lf 1630279) (lf 119855089664024) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 123151745384506) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7231871349203642138632) (lf 3227941) (lf 3227941))) (node (node (lf 6509830161) (lf 79166716444688) (lf 1099005860212703280) (lf 6509830161)) (node (lf 15101190289) (lf 123151745384476) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 116556554731596) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 882782497342259212) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13745036271623) (lf 107212047581200) (lf 7231925398996240449556) (lf 13745036271623)) (node (lf 15906201741) (lf 1008885487811264528) (lf 134155988795496) (lf 15906201741)) (node (lf 104576584825608357357895706) (lf 954855488301465640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 945837291984273428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 113260637044764) (lf 134148203610148) (lf 9346855575561)) (node (lf 1107986125593821334) (lf 100060658843672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 100060658876470) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 1099000918718709842) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428900450345598996) (lf 131952334995514) (lf 909820588183650346) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 1008898681950502940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 1117015860944044090) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178801) (lf 6789203534629336137736) (lf 3178801) (lf 3178801))) (node (node (lf 30239321546759) (lf 819734300642738192) (lf 9002920932959310135346) (lf 30239321546759)) (node (lf 102158438002440724053245970) (lf 981902372551442460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992432) (lf 9150539936938691559502) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3359067) (lf 1044912086343614476) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 8707754992490189996044) (lf 1204359)) (node (lf 31338833174565) (lf 8043537100045640073232) (lf 127555697705016) (lf 31338833174565)) (node (lf 64327672045651) (lf 8264925063722461151272) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 1008922873085821012) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 1008913528579162128) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 62125695688745) (lf 9150566924451595370512) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555816989) (lf 819750798014988334) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 14966669354) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 92369916067880) (lf 1098986069003108388) (lf 5570453523)) (node (lf 11585104751532957909018) (lf 116553870278680) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1080963973643862070) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 9002641686692668473352) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875768844) (lf 116561319460940) (lf 1044936275599491120) (lf 10478164982626875768844)) (node (lf 1053962173398212802) (lf 954863182198259740) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 1008922871206674504) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 111059801817096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 81367081975828) (lf 4630618117)) (node (lf 57728186064937) (lf 819734301850910736) (lf 8707854102468317904964) (lf 57728186064937)) (node (lf 134704470319301) (lf 963862685005856808) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 1080987064193646688) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15944059559947) (lf 13086818328) (lf 8707908119275567382548) (lf 15944059559947)) (node (lf 3825623077) (lf 117653515763736) (lf 3825623077) (lf 3825623077)) (node (lf 105181121531399715726983244) (lf 1116988373153153070) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056831) (lf 12348809272) (lf 1056831) (lf 1056831))) (node (node (lf 46731190542357) (lf 95668450836526) (lf 16375513124) (lf 46731190542357)) (node (lf 1728707) (lf 1008919572671741976) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1080963974449463350) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 801715503818375176) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 1062960569982206000) (lf 1269911)) (node (lf 43435743043599) (lf 113254932742172) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722712141) (lf 131949717749832) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424585) (lf 7231790286609372577804) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 8707628896098669903892) (lf 4765048839)) (node (lf 32438747488267) (lf 79169938063376) (lf 129755928952906) (lf 32438747488267)) (node (lf 135804116164807) (lf 954855485617045544) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 1004410478438940684) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 107213658325020) (lf 11408850980) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 92367298560024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 9150548926545760272430) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 1004418179181199434) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 1116999922186387510) (lf 8560172046994641551398) (lf 5838921751)) (node (lf 56630687948871) (lf 1117024657037197336) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 1008919572671742010) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 8560036922513145774088) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 79168729710608) (lf 7305793456577180106802) (lf 1335331)) (node (lf 15034073232) (lf 954876376337989660) (lf 15034073232) (lf 15034073232)) (node (lf 16175194287) (lf 117656066375756) (lf 16175194287) (lf 16175194287)) (node (lf 3227987) (lf 1044912086343516172) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 878294295977984016) (lf 8560090972305744085012) (lf 40133852274697)) (node (lf 26941189349415) (lf 7822347307946563190800) (lf 9003074085033454960744) (lf 26941189349415)) (node (lf 138003542139083) (lf 8265123222106065813544) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 1098959680724262932) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 26940249612297) (lf 119859854393372) (lf 909824986230177828) (lf 26940249612297)) (node (lf 8120639543) (lf 1008906378532012056) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 1008906378532044854) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 15571083368) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 10939760698) (lf 107763548586026) (lf 1269787)) (node (lf 57729259970569) (lf 819750793317302300) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 136347764326458) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326257) (lf 8117369107938839773192) (lf 3326257) (lf 3326257))) (node (node (lf 88859811120682653817520134) (lf 927820693310242832) (lf 127555295051826) (lf 88859811120682653817520134)) (node (lf 133605092925651) (lf 117656066375708) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107241) (lf 8265123242996786741326) (lf 132507192107241) (lf 132507192107241)) (node (lf 3244381) (lf 97865930522636) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 7453313345080875483148) (lf 90117)) (node (lf 127005875314855) (lf 1080943082922541072) (lf 8707908135768241799218) (lf 127005875314855)) (node (lf 133605361377491) (lf 1080987063388209180) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952553) (lf 1008919574550937678) (lf 17248952553) (lf 17248952553))) (node (node (lf 79791760605869319544422404) (lf 89619861930000) (lf 9002839851673342902292) (lf 79791760605869319544422404)) (node (lf 91277957943850287122137102) (lf 927820696397660176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003407855771) (lf 9150666016837537234984) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283577) (lf 115455096930340) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035244966473436856328) (lf 131952334995484) (lf 12348489764) (lf 10035244966473436856328)) (node (lf 8120639529) (lf 5100748824) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 927841584031531062) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1062970465587028060) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 116561319460936) (lf 828760191729549360) (lf 6107389979)) (node (lf 50033081294923) (lf 954858784151683100) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899561) (lf 123151745384520) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 101164197019656) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3309933) (lf 120955675049996) (lf 1597579)) (node (lf 57727649128487) (lf 6715398548333900709904) (lf 108864805060676) (lf 57727649128487)) (node (lf 64327672045637) (lf 819747496258879528) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 8855419057754612645974) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 89619862355984) (lf 9002920916466635718676) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 9150666003643397701648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718605853) (lf 981880382318657582) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 115455096930352) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 927848736896958504) (lf 13556596772) (lf 12013723795)) (node (lf 1515681) (lf 8322088984) (lf 1515681) (lf 1515681)) (node (lf 7852630117) (lf 927841587118587958) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 6789068426640514777096) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 13087244364) (lf 13153894448) (lf 221207)) (node (lf 51132458688581) (lf 1116992771199516700) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 1080981565829988424) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 120955406614536) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 909808493555646484) (lf 10000343173)) (node (lf 101716168335497) (lf 8264961079325340647440) (lf 111063962566726) (lf 101716168335497)) (node (lf 134705007206549) (lf 92367298707496) (lf 134705007206549) (lf 134705007206549)) (node (lf 136355885383892) (lf 1004410478170505224) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 9887797105876965343236) (lf 117660831105048) (lf 882796790993436708) (lf 9887797105876965343236)) (node (lf 7852154901) (lf 8321728536) (lf 7852154901) (lf 7852154901)) (node (lf 123160135155924) (lf 1080959575597350958) (lf 123160135155924) (lf 123160135155924)) (node (lf 974943) (lf 1004418178778546244) (lf 974943) (lf 974943))) (node (node (lf 10000416900) (lf 1080959575597105187) (lf 1099005860212703268) (lf 10000416900)) (node (lf 97926681115943859833552900) (lf 1080980466318344216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 119852807815226) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 9127100424) (lf 3408159) (lf 3408159))) (node (node (lf 999887088542466190) (lf 1117015863829921888) (lf 15570108464) (lf 999887088542466190)) (node (lf 13893197967) (lf 131948912115740) (lf 13893197967) (lf 13893197967)) (node (lf 13429788193594314358860) (lf 1008919572671742028) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260747) (lf 8559955859918876213260) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 909808493555744788) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1008885487811231760) (lf 120960372670546) (lf 10994736881380117200906)) (node (lf 1108007568553853078) (lf 1116985074618302504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 81370236092436) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 10939219996) (lf 108856349163556) (lf 11745222795)) (node (lf 101717107859607) (lf 954858784151683096) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 8855446057362144362542) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 1062960569982378058) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429905047) (lf 13086851130) (lf 8560235097389424853030) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 92362869375004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1117009263874179130) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 882780298319101960) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 963849490866044944) (lf 9002893911361545863218) (lf 1368227)) (node (lf 1728595) (lf 113258019799068) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1080987063388209228) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 93467883945996) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 7453367388276404027404) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 6715371526736136437776) (lf 107764488110136) (lf 6715398561535624495238)) (node (lf 8929206034056162730178) (lf 131949717749788) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 8265105231896812109908) (lf 7852679219) (lf 7852679219))) (node (node (lf 79174032212100) (lf 927831143100301328) (lf 8117450179329202356244) (lf 79174032212100)) (node (lf 131403384971407) (lf 954842294161932304) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 819750794525327406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 120952655151140) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805715085) (lf 10939760668) (lf 891820483057057828) (lf 10805715085)) (node (lf 16711622839) (lf 119852807700504) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 1008906378532159542) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 630578717843881992) (lf 3211529) (lf 3211529))) (node (node (lf 119857170497674) (lf 131952334995528) (lf 1044932977064558640) (lf 119857170497674)) (node (lf 99739700883462732043010058) (lf 1080959575597105180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461608) (lf 954876376337989704) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506487) (lf 7453367386077380771848) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3408241) (lf 8707854071681992327180) (lf 1089541)) (node (lf 31339370061861) (lf 7822203192758487072784) (lf 8707773037675025088580) (lf 31339370061861)) (node (lf 12544308438262509879364) (lf 8855256902879259574312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 1008923972597448790) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 92369915805720) (lf 120956211920916) (lf 11476787339)) (node (lf 3959873587) (lf 95660598853656) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057741) (lf 95665833590830) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227553884) (lf 120952655151152) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 1080956277062172707) (lf 1098989367538040868) (lf 14161436819)) (node (lf 565315) (lf 119852807847960) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8265105215404137693238) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 8117233999950018412552) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 1117005970372755534) (lf 1098986069003108400) (lf 778263)) (node (lf 51132458688525) (lf 113254932627484) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 1080983764853276744) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 9003001974662858768392) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1062930883167944724) (lf 13221666949)) (node (lf 101166412513416) (lf 79169937948688) (lf 129755660517446) (lf 101166412513416)) (node (lf 1098999269653364884) (lf 963862685005971496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147479) (lf 9127583752) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940491) (lf 136350381572120) (lf 990883183660941348) (lf 9731940491)) (node (lf 7852040213) (lf 92363808899096) (lf 7852040213) (lf 7852040213)) (node (lf 794719) (lf 9150512897748741242926) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 1044942872669577284) (lf 2105591) (lf 2105591))) (node (node (lf 116558232961156) (lf 100066497462326) (lf 11140464678) (lf 116558232961156)) (node (lf 125357547602052) (lf 117656066375704) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 8322089018) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 1098953083654012936) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 131952335093872) (lf 1062970465587003440) (lf 6509830173)) (node (lf 131405532717255) (lf 116553870311452) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 1008922871206674508) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 76969035464716) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 123156241842243) (lf 1062930883168043028) (lf 13356032135)) (node (lf 1053937981793255562) (lf 954842291477512208) (lf 129757136912476) (lf 1053937981793255562)) (node (lf 67626206978123) (lf 8265096200508301541416) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122665) (lf 828743701672427540) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 13086818332) (lf 120952453464100) (lf 13892968591)) (node (lf 1107986675685277862) (lf 95665833492504) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1153045214564941984) (lf 1080959576402952238) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 990907373118521426) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759285257) (lf 119859854393402) (lf 8707908129171172032550) (lf 31337759285257)) (node (lf 963883583311200390) (lf 954855485616750620) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642313) (lf 1080983764853276730) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 1044909887320358920) (lf 3440943) (lf 3440943))) (node (node (lf 10773348921001831055364) (lf 79173158895632) (lf 111062620389426) (lf 10773348921001831055364)) (node (lf 63228026183699) (lf 1080980466318344220) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129722695729) (lf 131949717749836) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424599) (lf 909804095509233676) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 8707745985290935238668) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7600815242275805528080) (lf 8707773031077955321912) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 783718698971414568) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 9150566961834990714964) (lf 16443662547) (lf 16443662547))) (node (node (lf 92368641532036) (lf 981874338628845584) (lf 7453376399873705295892) (lf 92368641532036)) (node (lf 130853629149326) (lf 963849493416689680) (lf 130853629149326) (lf 130853629149326)) (node (lf 53332555817045) (lf 8043600166933097791534) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410180968632) (lf 882798991828877354) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1812111379) (lf 92369915953192) (lf 990899676335603748) (lf 1812111379)) (node (lf 67623924883483) (lf 8321974296) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990819) (lf 954863182198439990) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 76974940848136) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875818004) (lf 10939760712) (lf 891813885987192880) (lf 10478164982626875818004)) (node (lf 129207314800843) (lf 100060390408220) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1080977167783411784) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 9002893888271801679880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 9003074034455920082956) (lf 4630585349)) (node (lf 57728185999397) (lf 8855220860888101011472) (lf 127556503011396) (lf 57728185999397)) (node (lf 121510330785989) (lf 92364077482024) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 1008926171620704346) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624500363) (lf 10939219992) (lf 8560280123490093989908) (lf 13624500363)) (node (lf 1089971177395601554) (lf 5100503064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995575837) (lf 963865983540854830) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 11946156082) (lf 1056887) (lf 1056887))) (node (node (lf 1946329107) (lf 92369916493864) (lf 14764703780) (lf 1946329107)) (node (lf 1614019) (lf 8322121752) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 9150593966940080570422) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 747672307484622856) (lf 3244315) (lf 3244315))) (node (node (lf 1319063) (lf 1008922877850550356) (lf 1098987168514752560) (lf 1319063)) (node (lf 59928551661581) (lf 136347495383068) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1117015860944044104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 666609713080860684) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 91269397528596) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1080943082922786832) (lf 115462277578826) (lf 1044936279962468488)) (node (lf 1761367) (lf 1116985074618269736) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1099000913752653832) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 8322048024) (lf 93461709930532) (lf 1140973575)) (node (lf 31339772796967) (lf 1008898681950502936) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 9150539919346505515054) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 13288333382) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 8560118003799113007142) (lf 5838675991)) (node (lf 47834058006599) (lf 1080987063388209176) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 131948912148538) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 7305658325498614562824) (lf 3309861) (lf 3309861))) (node (node (lf 1319057) (lf 756683904919994384) (lf 1099008059235991600) (lf 1319057)) (node (lf 16174932113) (lf 131948912148508) (lf 16174932113) (lf 16174932113)) (node (lf 16175194347) (lf 981902372551442508) (lf 16175194347) (lf 16175194347)) (node (lf 3539279) (lf 909804095509135372) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133315338247) (lf 89619861569552) (lf 7305712375291212873748) (lf 40133315338247)) (node (lf 1941645) (lf 1080943082922934288) (lf 134156257230956) (lf 1941645)) (node (lf 121510733439179) (lf 8265105207707556298792) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 9932890132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 26939175854093) (lf 116561319460892) (lf 828760191729549348) (lf 26939175854093)) (node (lf 1515577) (lf 927841584031383576) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 954863182198292534) (lf 876647) (lf 876647)) (node (lf 2105585) (lf 14764728412) (lf 2105585) (lf 2105585))) (node (node (lf 10330428896601853558792) (lf 131948912074810) (lf 11408900138) (lf 10330428896601853558792)) (node (lf 57729259987013) (lf 1080956277062172700) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 123153624596538) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211569) (lf 7231925392399170682888) (lf 3211569) (lf 3211569))) (node (node (lf 56628540153895) (lf 79168729743376) (lf 115460666966066) (lf 56628540153895)) (node (lf 102158438020455122562727954) (lf 1008923970718318620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242032) (lf 954876379022393422) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3391835) (lf 1062926485121531916) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 111060070252556) (lf 1335431)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 129754720993336) (lf 22542605918217)) (node (lf 51132995624981) (lf 9150368779262130241576) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 9150666041026793046100) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 1080953530431176720) (lf 111060607123476) (lf 2885804043)) (node (lf 62125695688721) (lf 981863891926204432) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398294605) (lf 95662343929902) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255135803) (lf 990885382885965866) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 92363809120296) (lf 909835981346619428) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 117653516124184) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 1116992771199696950) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 666607514057605128) (lf 3375377) (lf 3375377))) (node (node (lf 270363) (lf 123156241842252) (lf 1062950674377408560) (lf 270363)) (node (lf 981897982089117834) (lf 963870381587218460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960491) (lf 1080980466318344264) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 8560199052099731406856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 801722100888141844) (lf 2483200005)) (node (lf 57727649128457) (lf 819734302119346192) (lf 9003002007648207601732) (lf 57727649128457)) (node (lf 117112149942421) (lf 981877083783774248) (lf 117112149942421) (lf 117112149942421)) (node (lf 136355885498596) (lf 1117015861212676192) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 42332338626571) (lf 113262784528408) (lf 9003056024455457079316) (lf 42332338626571)) (node (lf 3825623061) (lf 119852807454744) (lf 3825623061) (lf 3825623061)) (node (lf 105180088500219139439820828) (lf 95665833705518) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007735) (lf 14966784056) (lf 1007735) (lf 1007735))) (node (node (lf 1677893637) (lf 107214061240366) (lf 1044956066809085988) (lf 1677893637)) (node (lf 1613893) (lf 1080977167783411736) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 1116992771468492854) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473693) (lf 828737101985251336) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 1098989367538040880) (lf 1269903)) (node (lf 12322920488879339945998) (lf 116553870278684) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930637) (lf 136347764326472) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 7305577262904345001996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9002776801278559600660) (lf 9597689991)) (node (lf 58827831894059) (lf 927820693310603280) (lf 134153975529546) (lf 58827831894059)) (node (lf 118211661586583) (lf 963862685006004264) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 1004413776973873164) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 95668450738204) (lf 1098971775351734308) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 819750793317302296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 963865986091106350) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 13556768842) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 100066497888310) (lf 108862791794726) (lf 12282159251)) (node (lf 47834057990151) (lf 131949717749784) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 1117005965339246650) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 8707610875103090622472) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 79169669234704) (lf 107764085456946) (lf 303139)) (node (lf 16107815056) (lf 963883575726948380) (lf 16107815056) (lf 16107815056)) (node (lf 16040943823) (lf 1008926169741606988) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 1062926485121433612) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 819744752043212816) (lf 8707664924895688933396) (lf 40134926016521)) (node (lf 26941189349391) (lf 7896134284241535614992) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733373595) (lf 8855419032465845207080) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 93464864047140) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035172900632860393480) (lf 123151745048604) (lf 11945787428) (lf 10035172900632860393480)) (node (lf 31339772715033) (lf 1080963973643681816) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 1080963973643714614) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 15838576735) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 13087244346) (lf 120957688315946) (lf 1946378259)) (node (lf 1477220814650114056) (lf 95661404307484) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132506789404841) (lf 113254932774984) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 8560090965708674318344) (lf 3375413) (lf 3375413))) (node (node (lf 100617059377319) (lf 954842291477118992) (lf 129754318340146) (lf 100617059377319)) (node (lf 118211795902611) (lf 1008926169741606940) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194349) (lf 9150566958536455831630) (lf 16175194349) (lf 16175194349)) (node (lf 3277149) (lf 8117369110137863028748) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 101164465455116) (lf 155653)) (node (lf 100617059360903) (lf 1116971880478375952) (lf 9003056040948131495986) (lf 100617059360903)) (node (lf 120410953375891) (lf 1117015860944044060) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 9150666037728258162766) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 92918464454791) (lf 107212047974416) (lf 7305793440084505690132) (lf 92918464454791)) (node (lf 91277957943849737030778894) (lf 8265096187314162008080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003407790235) (lf 1080956277868068904) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 122609640030244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956877) (lf 131954482479132) (lf 990893079265738788) (lf 9731956877)) (node (lf 8120639513) (lf 113254932627480) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 954863182198407222) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1099000919389798492) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957988797898440714) (lf 119857706909768) (lf 882803388063301680) (lf 85232590957988797898440714)) (node (lf 43435877294091) (lf 963865983540641820) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803241) (lf 131948912148552) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 8560117987306438590472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3342701) (lf 127552744914956) (lf 1335443)) (node (lf 31338833174537) (lf 783705503892357136) (lf 9002902928456405270596) (lf 31338833174537)) (node (lf 51132995510293) (lf 7822239234749645635624) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867123) (lf 981902374833176662) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403029131) (lf 107212048400400) (lf 115458653700116) (lf 10403029131)) (node (lf 1369155862660497424) (lf 1080943083728535568) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332555767885) (lf 1008901980485533742) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658419804) (lf 122609640030256) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 954870334661230632) (lf 990902974870536228) (lf 14161207443)) (node (lf 2105529) (lf 113254932774936) (lf 2105529) (lf 2105529)) (node (lf 7315693637) (lf 7896161326730020814902) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 7231790284410349322248) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 1008919577168183374) (lf 990899676335603760) (lf 221199)) (node (lf 59928551710789) (lf 100063880069148) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1117010363385823304) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 127552476479496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 9932406804) (lf 13221568645)) (node (lf 128105521160359) (lf 9150404794865009737744) (lf 115462009143366) (lf 128105521160359)) (node (lf 134704470204565) (lf 92364077596712) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 909801897895477256) (lf 2023543) (lf 2023543))) (node (node (lf 9887797112474236461066) (lf 123156241842200) (lf 909818389160312868) (lf 9887797112474236461066)) (node (lf 3825508373) (lf 783718697226534936) (lf 3825508373) (lf 3825508373)) (node (lf 15034196186) (lf 1116988373153185838) (lf 15034196186) (lf 15034196186)) (node (lf 909407) (lf 13154115652) (lf 909407) (lf 909407))) (node (node (lf 116558232961156) (lf 1116988376039227438) (lf 1099008059235991588) (lf 116558232961156)) (node (lf 125908377182341) (lf 1117009263874179096) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 123151745351738) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 990866690986508296) (lf 3440927) (lf 3440927))) (node (node (lf 1318945) (lf 123156242071648) (lf 15838576688) (lf 1318945)) (node (lf 16040714439) (lf 136347495497756) (lf 16040714439) (lf 16040714439)) (node (lf 16175177963) (lf 1117005965339246668) (lf 16175177963) (lf 16175177963)) (node (lf 3293515) (lf 8707529812508821061644) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 9932505108) (lf 13355835527)) (node (lf 11745452171) (lf 1080943082922901520) (lf 134154512400466) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 92367298854952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 747678908379611156) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 4496769052) (lf 111055640854564) (lf 13892706443)) (node (lf 135802102669479) (lf 1008901980485435416) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 9150593962542034059310) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034801) (lf 1062972121162809418) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 113260637044794) (lf 120957419880486) (lf 963870385950048390)) (node (lf 98531217821735768159698950) (lf 92363808899100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 116556554731578) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 909801896485978120) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 1008885487810838544) (lf 108863597101106) (lf 1400995)) (node (lf 50033618231379) (lf 963886874261880860) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 1117015860944044108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490133) (lf 801717702841729036) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 107761535320076) (lf 1106053)) (node (lf 8486322024707362447522) (lf 756683906128085008) (lf 8707746009480191049784) (lf 8486322024707362447522)) (node (lf 8043744303020015894674) (lf 136347764326428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 9150548947436481200212) (lf 7718199347) (lf 7718199347))) (node (node (lf 756683911430455428) (lf 927848735286345744) (lf 8560172037099036901396) (lf 756683911430455428)) (node (lf 131403384938639) (lf 8265105194513416765456) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 819750794793762862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284664) (lf 882796792805621798) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 13087244316) (lf 909834881834975268) (lf 10805715081)) (node (lf 136901614297257) (lf 123151745237016) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925315) (lf 1080963973643829302) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 6567671468958578475016) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 131954482479176) (lf 1062947375842476080) (lf 51129237020685)) (node (lf 99740291179273090748661770) (lf 1116988373152940060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425576) (lf 963883575726948424) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522871) (lf 107761266884616) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3441009) (lf 9003001976861882023948) (lf 872488965)) (node (lf 26940786647049) (lf 7895990169053459496976) (lf 115461874925636) (lf 26940786647049)) (node (lf 12544308438262509879316) (lf 9150404808059149271080) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 9150666042126304673878) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624270987) (lf 95668450738200) (lf 127553281785876) (lf 13624270987)) (node (lf 3959840787) (lf 100059182235672) (lf 3959840787) (lf 3959840787)) (node (lf 53332555702301) (lf 95662612480046) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020088513050675347548) (lf 134148203995184) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7748434236364146507923) (lf 1080956280485314600) (lf 14093533220) (lf 7748434236364146507923)) (node (lf 581699) (lf 123151745384472) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8265123229802647207990) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 8559955857719852957704) (lf 3473689) (lf 3473689))) (node (node (lf 778255) (lf 113262784905294) (lf 945864778902454320) (lf 778255)) (node (lf 59928551710733) (lf 116553870163996) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 1117012562409111624) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 8707908112678497615880) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 1098959680723779604) (lf 882786900221427845)) (node (lf 127555698237606) (lf 954842291477364752) (lf 134153707094086) (lf 127555698237606)) (node (lf 1098995421161226388) (lf 981877083783888936) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 14966390792) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 136352529055768) (lf 1044926379994693668) (lf 9731940485)) (node (lf 1387139474911428628) (lf 92364077334552) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 778331) (lf 927837189072076846) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1062957271447494724) (lf 2105583) (lf 2105583))) (node (node (lf 14228299908) (lf 107214598111286) (lf 990883183661023270) (lf 14228299908)) (node (lf 1026937276495052932) (lf 1008926169741606936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 116553870311482) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 747672308155727880) (lf 3178789) (lf 3178789))) (node (node (lf 2214797329) (lf 136350381604984) (lf 1098999263142838320) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 117653516156956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1080980466318344268) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 801717702841630732) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7305658333200028598407) (lf 131952334995523) (lf 1098959680723877908) (lf 7305658333200028598407)) (node (lf 1400973) (lf 963849490866470928) (lf 134155183489116) (lf 1400973)) (node (lf 51133398212635) (lf 8855392010868080934952) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077753) (lf 891794096455729172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 10939367452) (lf 127550328537124) (lf 7600842263877932630150)) (node (lf 1107986675685277846) (lf 100059450884120) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 843877) (lf 1116988373421981742) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 1004423677276291154) (lf 17249018081) (lf 17249018081))) (node (node (lf 84626873552489231146975240) (lf 123156241842234) (lf 9003056034351061729318) (lf 84626873552489231146975240)) (node (lf 1035941177349128326) (lf 963862685005709340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 1117012562409111610) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 1062924286098276360) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 756683904920027152) (lf 8560199075189475590194) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 1117009263874179100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186161) (lf 136347764326476) (lf 70926084186161) (lf 70926084186161)) (node (lf 3473751) (lf 9395634188) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 9002893890470824935436) (lf 1597573)) (node (lf 1384489) (lf 7822176171160722800656) (lf 115461069619256) (lf 1384489)) (node (lf 1744981) (lf 783718699239850024) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 8855446078252865290324) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 981891930814890000) (lf 108861583835156) (lf 1138699)) (node (lf 130853629116558) (lf 8265123208911926280208) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332555817037) (lf 8264961095818015064110) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 1004410480452206634) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 107213658472488) (lf 1044942872669356068) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 5100863512) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1597603) (lf 981884780365316150) (lf 1597603) (lf 1597603)) (node (lf 3244301) (lf 8559919828922833928200) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 8322089027) (lf 909828284765110320) (lf 10478164982626875817996)) (node (lf 120410416439435) (lf 100060658843676) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 1117005965339246664) (lf 8255283307) (lf 8255283307)) (node (lf 3473723) (lf 108860778528776) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 747678904554389524) (lf 1409392645)) (node (lf 57727112224777) (lf 9150368766067990708240) (lf 129755526299716) (lf 57727112224777)) (node (lf 134705007206611) (lf 927833887450021928) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 1117012562677792858) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 13086703640) (lf 8707854076080038838292) (lf 7453250302387237781643)) (node (lf 133052920774802) (lf 113254932381720) (lf 133052920774802) (lf 133052920774802)) (node (lf 68725718556701) (lf 981880382318772270) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 14966734898) (lf 1056879) (lf 1056879))) (node (node (lf 5704425491) (lf 107213659013160) (lf 15570108452) (lf 5704425491)) (node (lf 1630403) (lf 954876376337989656) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1008906380411404342) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 765686706262540296) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 1117009268907638868) (lf 13556596784) (lf 1319055)) (node (lf 59929625468941) (lf 8321974300) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 123153624596552) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 666609713886167052) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 6567806583544469602324) (lf 2617368583)) (node (lf 127555698237576) (lf 1116971880478621712) (lf 120959835799626) (lf 127555698237576)) (node (lf 12618104422856248672278) (lf 92367298822184) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 666609717040283660) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 13087244312) (lf 801734195516096548) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 1080956277062172696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827035) (lf 954858786836348974) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 14966898758) (lf 2056415) (lf 2056415))) (node (node (lf 3691175955) (lf 1008906383028650038) (lf 7305793449980110340134) (lf 3691175955)) (node (lf 56630151028807) (lf 1117015860944044056) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781927) (lf 136347495530554) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 91268592222216) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 783705503086870544) (lf 101167015591986) (lf 15100813457)) (node (lf 16175079569) (lf 136347495530524) (lf 16175079569) (lf 16175079569)) (node (lf 16175194343) (lf 1008923970718318668) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 9395535884) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 107212047613968) (lf 7748434233061047418900) (lf 13745036271621)) (node (lf 15839084684) (lf 1116971880478769168) (lf 8707908158857985982556) (lf 15839084684)) (node (lf 138003542139091) (lf 8855401018067335692328) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 14966489108) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26939175854089) (lf 117658683621404) (lf 882803388063301668) (lf 26939175854089)) (node (lf 3825655849) (lf 954863182198259736) (lf 3825655849) (lf 3825655849)) (node (lf 942187) (lf 963870381587251254) (lf 942187) (lf 942187)) (node (lf 2105569) (lf 14967079004) (lf 2105569) (lf 2105569))) (node (node (lf 10330428900450345598984) (lf 136350381572154) (lf 9002812842170206535722) (lf 10330428900450345598984)) (node (lf 40136939708425) (lf 1116985074618007580) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 1117024657037197370) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 7305712368694143107080) (lf 3244337) (lf 3244337))) (node (node (lf 30239724199943) (lf 79169669267472) (lf 9002956961756329164850) (lf 30239724199943)) (node (lf 102158438020456222074355730) (lf 1080981565829988380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209264) (lf 8043744299713359953998) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3490139) (lf 1098955282677366796) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 8117477196528920117260) (lf 1597575)) (node (lf 57727112241189) (lf 8855193839290336739344) (lf 134152767569976) (lf 57727112241189)) (node (lf 64327135158341) (lf 783718702461075496) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 1080980467123880020) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 1080971122617221136) (lf 8117477200926966628372) (lf 2885902347)) (node (lf 62125695639569) (lf 8855446040869469945872) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398294557) (lf 95662612365358) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 107758515421232) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 107213658587176) (lf 13288128548) (lf 10403094675)) (node (lf 516155) (lf 123151745351704) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 100063880249398) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 6124985639985762959368) (lf 3408145) (lf 3408145))) (node (node (lf 270359) (lf 123158389325900) (lf 1098979471933243440) (lf 270359)) (node (lf 1053955576127045770) (lf 981884780365135900) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266891) (lf 1117009263874179144) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 8707773004689676255240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 828743699055018004) (lf 4630683653)) (node (lf 57728185999369) (lf 7822239221555506102288) (lf 8707908145663846449220) (lf 57728185999369)) (node (lf 134704470319253) (lf 1008898681950650408) (lf 134704470319253) (lf 134704470319253)) (node (lf 136355885498580) (lf 1117024657305698416) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 15944059559941) (lf 116553869975576) (lf 9003074038853966594068) (lf 15944059559941)) (node (lf 7852204083) (lf 123151744991256) (lf 7852204083) (lf 7852204083)) (node (lf 123709890978005) (lf 954858784151928878) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007727) (lf 891820484734795844) (lf 1007727) (lf 1007727))) (node (node (lf 5704458261) (lf 963865988708352046) (lf 1062970465587003428) (lf 5704458261)) (node (lf 46734412161093) (lf 113258019799064) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 5100863546) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 882780298319003656) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 117660831416406) (lf 14093533232) (lf 1826971)) (node (lf 12322920488879339913230) (lf 117653516124188) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429734148749317144652) (lf 954876376337989708) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490121) (lf 7453151215494289850380) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 801722100888240148) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 954842291477479440) (lf 8707854105766852788298) (lf 10994520702000933650442)) (node (lf 1108007568553951430) (lf 981877083783921704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 9396019212) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 100066497314844) (lf 97859890708516) (lf 9731956871)) (node (lf 101717107957927) (lf 95661404307480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922204) (lf 8265123225404600696878) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153058960071049438) (lf 14966931530) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14429642899) (lf 107214598537270) (lf 8560181054193896308774) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 136347764326424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 113258019799098) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 93467615510536) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 79169937670160) (lf 8117450195821876772914) (lf 319523)) (node (lf 131956429406352) (lf 1008919572671741980) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 1080983764853276748) (lf 16040943791) (lf 16040943791)) (node (lf 3293523) (lf 1098955282677268492) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926082057) (lf 878301992559493136) (lf 9002812830075578630164) (lf 40134926082057)) (node (lf 61026184060971) (lf 8043708236831480463376) (lf 61026184060971) (lf 61026184060971)) (node (lf 138003542139035) (lf 8855446054063609479208) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554745) (lf 107758515421220) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035244958226898321416) (lf 123156241842204) (lf 990889780730806308) (lf 10035244958226898321416)) (node (lf 66524279136297) (lf 1116992771199516696) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 1116992771199549494) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 15839518828) (lf 3227907) (lf 3227907))) (node (node (lf 1946378251) (lf 10939367496) (lf 127554758180906) (lf 1946378251)) (node (lf 1477237857281687560) (lf 95662343831580) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835915945) (lf 116553870311496) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 8707664918298619166728) (lf 3391797) (lf 3391797))) (node (node (lf 96218610196615) (lf 963849490866077712) (lf 134152364916786) (lf 96218610196615)) (node (lf 133605361361107) (lf 1080983764853276700) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194345) (lf 981897976786665550) (lf 16175194345) (lf 16175194345)) (node (lf 3318163) (lf 8560090967907697573900) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 8707691942095406694412) (lf 90119)) (node (lf 127005875364007) (lf 79173158928400) (lf 9003074055346641010738) (lf 127005875364007)) (node (lf 133605092909203) (lf 123153624596508) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 1080977168588996686) (lf 8255348851) (lf 8255348851))) (node (node (lf 92918464454789) (lf 89619861962768) (lf 7453367392674450538516) (lf 92918464454789)) (node (lf 96218744414351) (lf 8855391997673941401616) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 1116985074887098408) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 778276) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956873) (lf 136350381572124) (lf 1044936275599491108) (lf 9731956873)) (node (lf 66524279021593) (lf 116553870163992) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 963870381587365942) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 5460866824533992112136) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 123158389325896) (lf 11945787440) (lf 14698111123)) (node (lf 58829174300683) (lf 981880382318559260) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621465828) (lf 136347495530568) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408183) (lf 8707691939896383438856) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3285391) (lf 129751768203276) (lf 1597587)) (node (lf 57728185999399) (lf 783705504831881232) (lf 111063828348996) (lf 57728185999399)) (node (lf 64327672045589) (lf 7896026211044618059816) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131123) (lf 8855446079352376918102) (lf 8121131123) (lf 8121131123))) (node (node (lf 11476770955) (lf 10938974232) (lf 8117513229723985657876) (lf 11476770955)) (node (lf 1369155862660448272) (lf 1116971880747565072) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725987057749) (lf 1080959575597203502) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619436) (lf 778288) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 963877533915988008) (lf 1044946171204288548) (lf 12013756563)) (node (lf 17181376672) (lf 116553870311448) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 8265096208204882935862) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 7305577260705321746440) (lf 3375385) (lf 3375385))) (node (node (lf 778267) (lf 1008919579315667022) (lf 1044942872669356080) (lf 778267)) (node (lf 42336231399437) (lf 4832313372) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 117656066375752) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 129751499767816) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 990873288056274964) (lf 10000375941)) (node (lf 128104447402121) (lf 819734305340571664) (lf 120959567364166) (lf 128104447402121)) (node (lf 1098999269653364932) (lf 927833887450136616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147507) (lf 945830694914506760) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887797112474035109892) (lf 131948911812632) (lf 945847186716147748) (lf 9887797112474035109892)) (node (lf 7852204069) (lf 819747494782369816) (lf 7852204069) (lf 7852204069)) (node (lf 14832845012) (lf 95665833738286) (lf 14832845012) (lf 14832845012)) (node (lf 115457138689183988937637950) (lf 14966882372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14228299922) (lf 95668451377198) (lf 801731996492890150) (lf 14228299922)) (node (lf 125358554259650) (lf 116556554731544) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040927463) (lf 131948912115770) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 1044909887320260616) (lf 3473695) (lf 3473695))) (node (node (lf 2214830105) (lf 123158389555296) (lf 16375513136) (lf 2214830105)) (node (lf 13893165199) (lf 8322088988) (lf 13893165199) (lf 13893165199)) (node (lf 16175177957) (lf 963886874261880908) (lf 16175177957) (lf 16175177957)) (node (lf 3342667) (lf 9002677717688710758412) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 10939293724) (lf 990873288056373268) (lf 11208417415)) (node (lf 15772016811) (lf 1116971880478736400) (lf 9003002015344788996178) (lf 15772016811)) (node (lf 1794139) (lf 8265069178910537269288) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 81370236190740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 13086703644) (lf 115454224236580) (lf 11745222791)) (node (lf 135801968418983) (lf 1080959575597105176) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 1008901982364893230) (lf 17248821469) (lf 17248821469)) (node (lf 8658034785) (lf 14093639762) (lf 8658034785) (lf 8658034785))) (node (node (lf 13745439023113) (lf 116561319460922) (lf 127554489745446) (lf 13745439023113)) (node (lf 127008023109831) (lf 92364077334556) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 1008923970718318650) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326251) (lf 9127198728) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 1080943082922508304) (lf 8560181060790966075442) (lf 1466531)) (node (lf 63227757764691) (lf 981901273039798300) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 123153624596556) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 828739301008605196) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 8117450174931155845132) (lf 1138821)) (node (lf 8486285992611741450374) (lf 756683907067609104) (lf 108863999754296) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 6715398561528040243240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 963886876812034132) (lf 16577896691) (lf 16577896691))) (node (node (lf 92368171745412) (lf 954870333050617872) (lf 8707745989688981749780) (lf 92368171745412)) (node (lf 96218677297294) (lf 8855401004873196158992) (lf 96218677297294) (lf 96218677297294)) (node (lf 9224371956382669815962) (lf 7822239238048180518958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 11140849702) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 720655664502898824) (lf 783718705078321192) (lf 945863679390810148) (lf 720655664502898824)) (node (lf 16711622825) (lf 131948912001048) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 1116992771199664182) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 6789032397843495747592) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 136350381572168) (lf 1098976173398310960) (lf 10477894764999764770828)) (node (lf 99740291233316286277107722) (lf 95665833492508) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465768) (lf 981897974504865864) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359035) (lf 8560172030501967134728) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 8707908114877520871436) (lf 1409359877)) (node (lf 57727649128485) (lf 8043564121643404345360) (lf 8560235113882099269700) (lf 57727649128485)) (node (lf 12544308434414017740820) (lf 819747499480105000) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 8855446081551400173658) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476885643) (lf 100066497314840) (lf 129752305074196) (lf 11476885643)) (node (lf 100067571941522) (lf 3892543512) (lf 100067571941522) (lf 100067571941522)) (node (lf 68725987057693) (lf 927837185985019950) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498824900700) (lf 828760194346844210) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1220629) (lf 1080956277062393896) (lf 1044950569250865188) (lf 1220629)) (node (lf 614467) (lf 131948912148504) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 8855419040162426601526) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 8707529810309797806088) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 963886881576763476) (lf 13288128560) (lf 86441664369572614215221262)) (node (lf 59929625468997) (lf 123151745237020) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 119855089664072) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 9003056017858387312648) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3416479) (lf 747678905225494548) (lf 1105927)) (node (lf 127554691580040) (lf 963849490866323472) (lf 9003056051943247773766) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 1008898681950765096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896951) (lf 990866691188293640) (lf 7986896951) (lf 7986896951))) (node (node (lf 79174300680324) (lf 8321785880) (lf 1062940778772611108) (lf 79174300680324)) (node (lf 1387172460663029780) (lf 927833887449874456) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 778327) (lf 8265096203806836424750) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1062972120760156228) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1098969576328527910) (lf 1237015)) (node (lf 1026937276495052932) (lf 1080983764853276696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 119852807847994) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 6789149491433807593480) (lf 3195173) (lf 3195173))) (node (node (lf 6509830169) (lf 136352529088632) (lf 1062977062656868400) (lf 6509830169)) (node (lf 16175079631) (lf 119852807847964) (lf 16175079631) (lf 16175079631)) (node (lf 7584210991) (lf 1117009263874179148) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 828739301008506892) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 89619861536784) (lf 6789203541226405904404) (lf 1122313)) (node (lf 1941675) (lf 981863889644388368) (lf 129757942218856) (lf 1941675)) (node (lf 104576584825608357357961242) (lf 9150539916047970631720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515496) (lf 909808494965243924) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 13086851100) (lf 129749620228132) (lf 1187857)) (node (lf 1107986675685179542) (lf 100060390408216) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 876645) (lf 100060390441014) (lf 876645) (lf 876645)) (node (lf 2105593) (lf 1044950569250971730) (lf 2105593) (lf 2105593))) (node (node (lf 10330320810210796666888) (lf 123158389325882) (lf 9003074048749571244070) (lf 10330320810210796666888)) (node (lf 1035945575395639430) (lf 981877083783626780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129453998121) (lf 1080987063388209210) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 1098953083654111240) (lf 3506479) (lf 3506479))) (node (node (lf 30239724216359) (lf 783705503086903312) (lf 8707773027779420438578) (lf 30239724216359)) (node (lf 102157552558725185994768402) (lf 116556554731548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 8265096221399022469198) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 990868890009862156) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 108861046964236) (lf 1138823)) (node (lf 26940786663461) (lf 7895963147455695224848) (lf 120958627840056) (lf 26940786663461)) (node (lf 51132995625029) (lf 7822203205952626606120) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 9150593983432754987092) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 1008895936393117712) (lf 8560181044298291658772) (lf 2885787659)) (node (lf 26941189333009) (lf 8855419019271705673744) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057755) (lf 9150404811357684154414) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 11409285162) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 92363808899107) (lf 1062957271447273508) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 113254932742168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8929278100447367282850) (lf 1008906378532192310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 8707493781512778776584) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 13087244360) (lf 12348489776) (lf 10478164980977407000588)) (node (lf 129207314768011) (lf 927841584031383580) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 113258019799112) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 9002902895471056437256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 765693303332306964) (lf 2483134469)) (node (lf 31339370061833) (lf 783705508321542160) (lf 134153572876356) (lf 31339370061833)) (node (lf 121510330785941) (lf 954855485616898088) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 9150666047623862812768) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1155085) (lf 10939334680) (lf 9003001981259928535060) (lf 1155085)) (node (lf 1089971177395601554) (lf 116553869918232) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718491165) (lf 1008901980485648430) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 882806688410271800) (lf 1056863) (lf 1056863))) (node (node (lf 1946361877) (lf 819750800632234030) (lf 15838576676) (lf 1946361877)) (node (lf 1663171) (lf 963883575726948376) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 9150666024534118629430) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 74770012209160) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 116561319788628) (lf 990902974870536240) (lf 1826977)) (node (lf 1695823) (lf 5100863516) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1117024657037197384) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375433) (lf 6567707499954620760076) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 93468420816916) (lf 2617434119)) (node (lf 1400875) (lf 79173159174160) (lf 127556905664586) (lf 1400875)) (node (lf 12618104422856248573974) (lf 927833887450169384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 76972189581324) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 92369915805724) (lf 909820588183601188) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 1116985074618007576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 8855401021365870575662) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 945866978798223434) (lf 2023663) (lf 2023663))) (node (node (lf 3691175943) (lf 1080963977066709046) (lf 107763280150566) (lf 3691175943)) (node (lf 43435608825863) (lf 123153624596504) (lf 43435608825863) (lf 43435608825863)) (node (lf 15503777959) (lf 8322121786) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 8117315064743311228936) (lf 3162407) (lf 3162407))) (node (node (lf 1843361) (lf 819734300642705424) (lf 8117396152626348228658) (lf 1843361)) (node (lf 16107962574) (lf 8322121756) (lf 16107962574) (lf 16107962574)) (node (lf 16175194319) (lf 1080981565829988428) (lf 16175194319) (lf 16175194319)) (node (lf 3195219) (lf 990868890009763852) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541666230281) (lf 756694357259911184) (lf 97866467393556) (lf 22541666230281)) (node (lf 1433647) (lf 79173159321616) (lf 9003056064037875679324) (lf 1433647)) (node (lf 121510733439131) (lf 963862687556223016) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 990873288258060308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 26939175837705) (lf 117660831105052) (lf 891810587452260388) (lf 26939175837705)) (node (lf 3825655833) (lf 963870381587218456) (lf 3825655833) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 981884780365168694) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 15570108511) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345582600) (lf 136352529055802) (lf 101166478721066) (lf 10330428900450345582600)) (node (lf 57729259986953) (lf 92367298560028) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 131949717749818) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 97865662087176) (lf 3309873) (lf 3309873))) (node (node (lf 88859811084653856798556166) (lf 79169937702928) (lf 120958225186866) (lf 88859811084653856798556166)) (node (lf 120410953392339) (lf 1117010363385823260) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188991536) (lf 8265105228598277226574) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3178845) (lf 6789203536828359393292) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 8707773006888699510796) (lf 1204363)) (node (lf 31339370061863) (lf 9150341744470226436112) (lf 9003002001051137835064) (lf 31339370061863)) (node (lf 46734814781461) (lf 819747495050919976) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1117009264142909524) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 1116982327450206224) (lf 8560199058696801173524) (lf 5033385995)) (node (lf 1369121227842846736) (lf 9150593946049359642640) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 68725718605901) (lf 954858784151781422) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 122608700391472) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 92369916100648) (lf 1044943972181000228) (lf 12013707411)) (node (lf 516151) (lf 131948912115736) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 8265069186607118663734) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 666607514862911496) (lf 3440913) (lf 3440913))) (node (node (lf 270351) (lf 131952334995532) (lf 891820483057057840) (lf 270351)) (node (lf 1053962173196812426) (lf 1008906378532012060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 116556554731592) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 9002920909869565952008) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 882786895388770324) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 7896026197850478526480) (lf 9003056050843736145988) (lf 89464347826477860678582308)) (node (lf 134705007206597) (lf 1080956277062320168) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 666607518017028104) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 42333143965709) (lf 116553870237720) (lf 801731996492808228) (lf 42333143965709)) (node (lf 3422855189) (lf 131948911755288) (lf 3422855189) (lf 3422855189)) (node (lf 123160135155924) (lf 981880382318805038) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007711) (lf 909834883244310596) (lf 1007711) (lf 1007711))) (node (node (lf 1946329093) (lf 963865983540813870) (lf 1098999263142838308) (lf 1946329093)) (node (lf 97926681079912863791333380) (lf 963886874261880856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 113254932742202) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 891787497707962376) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1098993765584617520) (lf 1237135)) (node (lf 13893198023) (lf 119852807815196) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314408012) (lf 963883575726948428) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162443) (lf 81373255860236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 882786895388868628) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 963849490866438160) (lf 8707908148962381332554) (lf 10994736881380318601250)) (node (lf 999917328870719638) (lf 1008898681950797864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 14966423564) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 107214597963804) (lf 101158828245028) (lf 11745239183)) (node (lf 101717107957911) (lf 95662343831576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348640) (lf 8855419035764380090414) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067577) (lf 990902975072010314) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 10939334714) (lf 111061815083046) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 783718697226534940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1008922871206674490) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424553) (lf 801715503818473480) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 927820693310210064) (lf 8560172053591711318066) (lf 352291)) (node (lf 131956429406352) (lf 1080977167783411740) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040911055) (lf 1117012562409111628) (lf 16040911055) (lf 16040911055)) (node (lf 3342675) (lf 91268860657676) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 89619861815312) (lf 101165002326036) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 8265069165716397735952) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003407855819) (lf 9150593959243499175976) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 122608700391460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035244966473436872716) (lf 123151745310748) (lf 1062947375842476068) (lf 10035244966473436872716)) (node (lf 66524279136281) (lf 100063880069144) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 100063880101942) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 16375513183) (lf 3252619) (lf 3252619))) (node (node (lf 3959660571) (lf 13086851144) (lf 129753781469226) (lf 3959660571)) (node (lf 1477237857281671176) (lf 95662612267036) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803301) (lf 117653516157000) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 9002812823478508863496) (lf 3424565) (lf 3424565))) (node (node (lf 127005338443943) (lf 981863889643995152) (lf 8560280139982768406578) (lf 127005338443943)) (node (lf 120410819158163) (lf 1117012562409111580) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175177961) (lf 8855446074954330406990) (lf 16175177961) (lf 16175177961)) (node (lf 3375457) (lf 8707664920497642422284) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c809534986f2147c1a0501f8752402e80f901d075e402a9a3c6d10d921a429a2c6e10d5148e61d583a724714d0e01c933ca683077c0508262a67f18f43098448a67b14941a147a78ffa1e9a99dc5350c754ce628185050d414cde27d84fd0d414a262ab9288a66b05040c953338b9e0c8414d80d505014cc6426884f10554cbe26586e909c54cb633f86870db94cae0508260a6534ca4295852724814ca688b852322314c9e095841285b30c7c16c470b8e161e82992c033067d4c8e16e9288a64302a41cd476990b61da298fd0390436413a98ec4cb09c6064498dc8012633213c39b420f83c6083a98bc0a907394a260f19288a62b1bbc1858326a62714c43428588a623069407f530f830211c2986c5cf053217d2985c0a9073d4c2634e83fd0915201e4048806a60f0c7c0f785cf050606a416d53058d36060c18c434b80960d2a981c1d7064d0ace30f812b05654c0606f92ff83a6043a97ec54500b20d8a97dc21b25f34a0c97bc08125eb1d3c385c8490e154bce084808ca5bf042406741eb83d64864299920b0a6214bc96f921a8f7f047c34941eba20607ac3df921c8d27011c0a1468f8d261b2c34752f18df21d42977c7e910b61c9a976c23525054bae35183b50b814b9e957879ea5cb09cc90d5215845e4a0a40fc4ff09f20db240bc4f7103a211c40647bfa5ca0b048ea47ab8b2e16f2382c5990b791bee3d186f9906e207a1aad17704f2465a0f5c5190a6a14e490d910324160cac01f835503d61eac3a787530df21bec38284f3102e1e9c19f85b90f7e15d23d5d1030a72482c01f851924291d86973876083d70d548818539241600fc0ed85352436146427f84f906e60de49078f8300c20db41df92110b2e1be43df81ea86ab440c29c920b007e0cac29a921b0a321eac9758355067d4bae8818539241600fc28c87a70e0a1d4c90ad2830f7f08bc8cb47ab874a0ecc90880a920091be63a987050f4e1d3437c87ab220614e4905803f065614c490c851909fe13ec3df907f242a0cfc1d283b32422401402380cf02123e0c1ce83b7077e483c29f805306c1485629c920b0a62486428084ff09f23aec1b98379241e3e0c030836d00860f1c01492ab021a022a3dfc7530e0a1e9c3a686f90f7e440c29c920b007e0cac29892190a3213fc27c921524220e9419f837306f2483c7c1806106da0edc1c68099200a4b5602092d4a42b14e490584ff09f64bac90a839ea5d7440c29c920b007e0cac29892190a3213fc27c834106e60de49078f83077e01841b65215883e109490b847324294b9628084fd05964b9296fd1030b6a487428084fd067614ec96f82cb23aa4b9683f811f05694b7e298910325bb0b0490e52d38cca058c17646ff8a0213f415a435586aa484496f87a70e0a1d4c3d186ff0e2a02a480292eb0a32025496e80c286ab4bac195851909f20254011801725a61e7c3d186f90dfe1efc406881f25ca486429785312206486c90e81db0b2e17041c68629076e13dc1b68355241d4b9697592d30f3e1be43df832b09f20254011801706e6483c1b683b7071a167c8bb80a7200a1e8c37f87150a32025497280c2a5d700e401992eb20094b4e195851909f20254011801725a6487429a853124364864881859706e6483c1b683b7071a1efc37c874d103a4a0c2b785bca5a70cac28c8343082a4b4a96fc32b0a3213f4011801f0152401401c8343082a4b7c9078373243214c490e8423083a485c90a847308214b7e27c8023002e4b7a975d2d71f054ba63df92e7908e1e7a972c7a70e0a1d4c88180ef002e003c9418215011a4b8e7c180f7232d4b862f383daa5bb02a48028039016645dc0ef92dd03d6440a96fc3bf06d94b760778017001e085403d808d1f054b6e00b800f01154b663df88470e994b5e00b800f25ab042404552d3a5a641fc00f800f02894b4e294803d08520d0a968c61d05694b3e332816308c14b360e581af09c21d0442d87fea5970b2c90e52c98cf61a0436e52c780920d2a962c1530c964b0e0ba92c18cee4afe397880910854af60da81b3052a1b5c17752bb8bb20a520a6c31f02a2193416d8677028f1e1442d88388127053400881468123024c0068090a56b0cdc95a45c38a9a09141718067042116fe2e184ef0b7d4ae69558142a56f165c1d485c0a56b16c4059839ca557047408d81c28eaf4aac3ab52b389b2178c1e6520d83ce48323d9c7fd0f654ac642387bea55f1be43d552ad8f564aae4238814a5330ccc94c50d78b32165c86b47db908e1d82380c7010fb54aa629f8360a54f1bec40b52a58a664a723d6c6fb0f594a8e3e088370fb14a863e28764a53f17043df884710391d664248758a53b0ccc1a5529b8a6214cc88c52998a7211141a747c58e0a1f1294bc75910921d8a94ac6e50ce54a4e4238756a523040c947c8050e4320c4390528d82ba0584014415b82be056c014528b89aa038406e802907fe122c24485ad07394a260358210a50f1e3c42d884aa50b047c1595213810a021c014464384ca0a4a31ec64309fa18f2906c11f0c2a0aca904d20d24260ecc904520d875a0e9c9064f9586e60de47ca528383b607aa940c06300ce070a93fc049069d49f6023814a9e0f49f4783802d00623eca783d27d1e3600dc783527d805e00d401d8f08a4f749ec81383b124d549ee1d983af2045) (ReplayFast.packedGroup 6 0x4f460ea84eaa79f4c6439453cd817e06629e5c35306f94f269d593c7900e20ca9e2d32502014f0e3e4871aa783178c14942838ba20a0a9dfc54d26b54ef62da8274a37f4e0c8df53bb8a660d1a9dcc101264a17d29dbc7210e754ed638087a4a76717342f753b1a7564e6e355937d904e20029a8c49109d54d363d387448ecf1d9c3a3534982a605c29a1c7070ffd016e02d805d03854cf63818744a5234a44997480f835e203a995c0ff0be64c963928834a63b1a5c404530f81ae0402983c6e3095e4eaa981c82f0be54bee2ec82908f331e6440552f38f1e0c62975c12b0c3e0ad2966c00d0032052a954c6a90a461aaa945c0db251548e629a85c8a42b132c966486583c64e6a431c37726a121860e5931c90bf0a64983485d80624bea270c6e709c1216e29192ea829b0bfc0a6485989aa4df2427c3ad247121361d99342909300cc9a4484786424d3241fc32b267920de19593249063167c9954809899a4c3a3fec6f126051fd619692a88f3b010497943918a424852140c3210501097e0ef825e84c7077c131426183be0982197c32f07210d76196835c86c70cb41b142db863e0b6a0fcc1dd03f107de0ee81f685070c84141438d865e0e3216bc31f05ad0b5618f82d4862f0c7418b428586420a1212ec1df04b90cfe195833e86870cac1a143f186620fc21afc32d06bd0d86196836086cb0cb41b243ed86620fb21fac33107e90fbe19883ee88e3133423843bb89a20eea39bc79d0e6d1e663ce87988f1b1e743c647838f3a1e0a398c79d0e611c963ce8724835f20240d747e590121f9239ec8090e791f4640487d08f7b20243fa472390121c8a3cdc8090f791cbe404872e80171e6c00547798f361de23aac79b0ea91c663cd87188e1f1e6c38747038ffa1c0a38bc7fd0e2d1f763fe87dc905f20c441747cf90621f3a3ddc8310f751db6418876c8fc720fc3f1477f907e1dfa3f5c83f0fd51ee641f87b8904f213c42647f3909e1fca3f0c84f0fc11e4642787908efb213c3be474b90b61d2a383c85b0e0d1fc642d87f08fd3216c3f447c990b61f223c7c85b0f1d1e1642d87848ff7209c3fd4185906e06123fcc8370ff11f0641b87c08eeb20dc3ba4715906e1c523b9c8490ee51d2642387488def211c37b47d5908e1f52363c8610d8d204e43286c690232174363480f90c61b1a406c85f0d8d1d2e42c86c689ef203c27b4749901a13da3a3c81309ed1d1640884f6835f1d240d747418e8e06ba39bc74b035d1cce3a281ae8e0f1d040d741858e660612005c70700151c0e381800a8dfb1bf400546f78dee002a271c1cb0996138c400884f0e6e05fc0c9884d0d321aa43ff93af90b61e3c1618318a75b012c220834e862b0c7418a4319863a0c6218dc31d063511be266846e88ab133c22a4457899e115a1dec4d107790e2e197838a871f0cbc1c74389865e0e221f9c33107e54eae26584e089bb132c26e44df8996137a1a6c33306994ea60eb900ea6b7078c9ad527f866649fa9b3c1e526cd4d8e19c9362a647155c991532f83a24cba9a0c59f26814c8619b9320a64f187c993530b866e4c2a9c3c061103d4b460f392d0a60b0c749825317866e4c5a97ec32d25f90d2e199834aa58f0ccc963530989aa4c221e6c4d90799121e26a848686930ccc1a4434f86660d3a1a3c333068d0e8619b83a087370cdc1cd4399866e0e62942c1e72509102e19c840a8423078c108420d83c60832109c1e304250abe0f382ae88270ce4209440d86721032105c1e304150dbe19a836e88cb135c232446389ae118a230c4d708c10ade0f382b68563079c15842b583ce0ad2135c1e504d50dc619a837086db0cd41b64369866a0da21b5c33506d50e7619b839c873f0cdc1cf44118672104222ec4d708b9117e26b845e89d7134c275448f89aa123a245c4d50915122626a8488891b13542465365866a4e1a9acc33926b1145628a9364a59f135c96742b383ce0aca9d3c0492549170e0f185c2a533012c94c53a580864d7c0a153a38a6218ea9d0c1d3064d4e7e0b8939d90061cae41f872aa737082c108855105254e66090814aa72f176414947438e8606ba9cac03d06814e4e29885892723141431d475f907e1d7a3f7c8090fdd1e2641f8788a71f018c0e1538d8bb218129c5c0771ec14e2636e828d03854e1e035855706e14e1607380e300510d061958340a7074e0c210841d21114e0e85284292459103e19c840ea703037c95d537f82fe064a9bec18926f7036c0e153798396202c0c9873f8f3a1cfa272c4cb09c90d36022834ca6ef15342c653758baa174c28b5373900620f641f883ca6e3132c0e584a909c140861d283b32041499e85b923b083e499a207c61f081d4dbe19c8333089946fe8d5906d083e46fa207c12b081d4db649888cd00ee22829b5cc53164201dc5335369966202fc4f45367866e16c428b53658a0e007410847678f361d9a9b1c12108214d8600a801d01114d7e00c8088a6bb44b420b9110a6b7017c108535989aa135c20553578aaa154436e53558672048420753538672103a9a8c53f00a615dc041881990321c363fe870ca69f078c2a6820ca69b0354141534b8dbe18b435452498a3e15da815c291203f17842ee8516a027404c91983772445404e1bc83752491403e37a8326a017402c809900f074a40aa809d00b203e)) (q (ReplayFast.packedGroup 6 0x542e329815905b554260e99507861e53d2a82c4af032911560a9864b08a9540e3c48792a7f312dc9fc55018f222042a7fc4b718bd53f62dd8acca9f7473c7d6822d228153e611890eca9ef14b41a0537da6fa1abaa7ac6ef064d38b62318e2c9017202ca7a9107045a4662a7ac23b046a437a405cf611f0a08bc79d478d89ca53c43c6880aa9e74a34231522985fe48a2a78c2ff02a2193416d54ef8ad6321aa76c16308c953ae24b8ac2a9d31a5c9d854e7839e05d292ec64b0ce548a60a894d48253402c427922907664972092c129024a070a1ffc3ff0989539661f8c85285a2dcaa71d259204e0e9c91a54e1895612b424a8c00a9bf011404754dd87ee1172a6dd4db095612bc55954db966612b456154d9879a0f5a93dd27b2461535e25584ad094a2fbaa6ac6e72847073ca1154d386121ff2a24c079289151fe0ac947ea89b1e3c18d5303896e16ec37081cb260e4c0c9d8459183921b8405f944c8b1f163c27c8590a6230724391873d2621533e05f94cea9a3035ca67c1c9260e4a3c07f54cd82b2194c0d7878b05b11d063a080fea6870fdc23040f58996054c9a184e481e705fc18e81c901ea063c07980f729971ccc395816c81eb1ce439a872b0e0e03d40b654c980a207e2a63c3ff0891520e2f19482a98b01e40ba54a78dea13aa9a8d4a726a2281453a8a55096e16ec370869902fe1aac42a873d13d2530e09b81c7032553060e59306a9531a5c355547d853617ca9b4c29b17194d46a5394a90dea4da49a8947ca97f05d4a5ec72f0f1552ee3c88728a8fb52a437a947d09d54ffe9ff8198a9731b0416c547da9524ea417986e129722f545d98ba30b761a6415586ab10a2212c3bf878f260a2ffc25e863d17da18cca3e54b98dc20724a5c85bb017e4fe4588813703321cf442a86ab0d5e51dc31984bd1ac552e65988d1b1aaa52de09b94b5855652ce34c817f063252c6a398192a6d3529ca5486f526a24da2a57c2c11edd4da6a5493a9061252bc9b4829d1aaa2ecc58880bf039204dc03b8103276e06629b4c29d0dc21a649b48bd5158216ec0e680770d56215442588530e461e3c41781010be603542e5942717194da614e93a905e61b840e4817f29624da459885bb27f152c60e4813700ee064c39c873b0e561c84a40816ca95f1b846318b75295e3102a54d4a9295b52b460284b71bc952b625784ab17a952a637094b103a24cbca5494ad1006200467e8d5517661e2498c88270b7602fca1086af0332065435d82c90586068c16c54b18dc230146b88de5295f07242dd80bf27f152a60e8932f1002201498c8721295252b46aa8bb3017e4c42a56c6e10d32138c9d885bb17a952a6370829d053652a4a318b752957528c62054a9971a138c65454a7954630246f48d75096e02fc0e4817f0d32065439c87350e761cac3c7872106320aac69b94a31c6e4ea4179830916b2320c09b8077294b05b40d480faa9471b8c27154a18086022aa4fc3bb293b1f3c402549b85564c12a4cc4a7039e524aa47c159291d525e08f82aea92b058c2315493a75652469be86a8a91f133c18e86530556523616c948b8f1a204a9d8c6e32761522614a81fd040a0c42a43d3850529521619c83370911520e0758294a90306a4080547f8ca60b62a3ecbed1582024c09e906d059e0a7414d8b75171a518c5d182ab176551ee00c8142a16f18cc0a090b68fd74f3c0c747d38fd61f3239bc7370fa551e60c381c2a8ef1a6434b8d6ca8c70c2419386cb0d9a518aa3ac857032951ce39e8796a7f305fc34c93f9032951c69e78198a8df1cac3995303900a1af4981546d90ae1aa2271c4af09c551ae18e878f0e0e0c640a7946985520bb2a33c7bd0f2d1f161de83bb0a7e1f141c7546586a20df2a31c1fb052a06fc177546187ee4b3aa04c1ef05ea45229e0c0eb278104ce0999408a8bf0bdca12545da54e1e82a2dc06f03da156c12954598086016c0445457808a0d22a2ac3e30899514e98c8194a8a3047c0a453c3a7860eeaa27c0d701fd51362dd932aa89701bc0ba544982a205d23a0c7210e81511e3f987caa77315bc03d93b8a88b13949ce8176a8871c6441254419fde3fa41d18feaa87f0e9c8d4543d8cba1b72a1dc383287317441dd54378c321b72140c5d1050150d6953874e8f8b1f143a25433a8660ec41d591a0a86746941d391b6a86316bc135532b81aa173c99553c3a78603faa17c7b906f950b60bf8699063550ae3dd88048fd71fac22b542980f20402a13c0d1034a17daa12c1d100f2508e272939d02e95086374939b265d507e0248348a83b075c275541b8e561c7aa0cc17f282f065498c880109bd50563aa87a8a8271da438d54118d360e0c238540f82b60bbaa06c0d90779502e99280fea81305ec0c954078b8e145aa02c0cd019600a2a01c48f091a0fdc2645401808e033a9f1c5bb0dc212dc0c0869707061aac9f18470a7ff1ce43958170a7fb1fc439a53fba6321d0a9fcc6ab10af1cfc42b53f7832a4edc07f53f5830611c29f9c26b04e94fc612b8274a6234c440ca53ef8a9a083a9f6c537068d4fae98c8198a7d3054c0ba53e78aae0dba9f2c69708e14f8e3de8854a7c34bc42e053df8272064a2fbc31b04ae0a4a2f8c5f70d6a17c29eec1cb27554f6e06f8292a7b3037c9cb53d7905e17d29eac17f03294f4e0ca931b2755) (q (ReplayFast.packedGroup 6 0x129c31584e12b574dcc33954eb957653ac55e55a58dd61a42a2ed45d0ae955ae11d956aab4701640fb55958a9a56b2a46c64d291955a604c83ab2b2955863c883189e433c8416082c31e353c8679082cb1e714a8e2ff85c90a06168c2d0932d2b193eee2a5836c818303047dd5093aac20fb283dc22f2ad11bfe1f184910dfd3eee022804b1e511bfe2438469075637222dcc5050421157e2d2839c8183030416580451e850fc62d8839e868b50d494140c1808a3ea205dc049008a012c015800f0a7214dc1a28533001202ec2108fa9001e00ac05d84212052003c01580bb084244e4007802b0176030421092728183003c01580bb084249c411a851925061d343a992af0e1a1c5c06040738b2e0eb4ad4807307d5030621084fb07e20e741db95b50abe04f40a0807f000e03022afc0f72b4246ca1f8d25b238e03dc1f5c099075a030a05dd0ad1e5214647df80bb09f61464822909b073a08d4941874d255e0edcada83bf212902ee05d90ae871b0b0483d40bba08a0eb42cb8099046a4a0c3a687530ea24ac438b86f92b52030c039d2e10b79002627e84fb0a3213e40158011001e003419883e32b4602ec37f80091f8a3ecc7e381db0c1201cc3a692af0faa0e347de85970e9214fc7dd836f05820fc47db438d873e0e7423383b707da56d4229836f1f7501ce11a85192505002685784fd09f6146427c838d208a08d4941874d255e002403990a3073a0efc1db95b5213101ce11a92830ea21be43a987170e9a4ac40ed83310132165c1d680730abe0fac1c74009846a4a0c3a792a70ea21be43a681db06621824004855f0b72424a2afc597075a1d242de855f1af9424e1f1909306de0fc696782b68013182411a92830e9a1f54957839f073a119c1db83f307da0024229836f2b4a42521c6c4fb0a3213e4ad5874d25da413481d860902320e34821839f073a0efc23383b72082567c29f837700a61f5c3d68360871b02642cb83ad1afa0ddc820836d06de0edc229838d25460fc2ad5c4fb09f20cc43ea95ab209a40ec30481e10232567c1f8846708a60e7c1b790432082026402986f6ab57146427d95aa8b7314fc1bb87491afa16e42ba55a98132165cad455ab846a4a0c3a9871703b641dc3ea83310232567c0398467073e426a37fcf1b1e6213f416082b51e4102ee008800f001a02ec37f82cb1e851bfe27e95ab0dfe0b2c3048115226e0b0c27d84f92b621f5c3ec87ad0f8256cc1d690f9073a0efc1db90f72b6b14fc1bb805306c156ce27c8d7d06ee43dc1b695a1076e43e404c8597071956c61f883f308a6119c1b7839f21ee43e41d683771af956be1bb924aab570ad4ad555ad85ba0842a64c541299156ae16182cb1f9902ee05d9028a3e314fc1bb8576817749cc27e801101763d2c15f82b51efd02ee08a851900560cc489c81db046a4a0c3a687530e2e02ec039c099075a1bdc06180731af902ee01582350a324a0c3a9870d0e9a13f427c80bb06ee496cad0924c81771f5408a823503b600ac008800d06620f8c05d8053249a0db41b783bf08a64b3c1f8860d056e47c205dc0bb0ded56a61d6838cab4f0b7415b40bb9afa02ec04055a586ee1fd2ad1d0ad24e20b2c89a54ed8cca53b2ad0c4fb09f20efc1b6933d802e0e7294fc0990b2e0eb494f838c8eb700dc0188f1083e71dd43ad41f1842e4a0a0eec1dd03e207cc99e559f823218341f9559d8a6a19022e0c3a50b2e1702aa0c5352a81566e94981f6aab30104aac55998022007c067559786861bec2de558d8a5e563242dc59910b55656234838eab274bc42de52b7818e128c95b5591810220642ba558f8a7e15d2385c03306821c2c040558d8bfe161aac5c7b30e891d863b0833eab131e2439955878a0617223f6c7cf0fd956169538572ab07054c92e9581a57e05c2abfc5a5262d55f60298082aaf71724abcc50b0c7555de3a792a7249155d62dc8748aae70ac415785050032084aab8c097018555be2818212a78700cc1bb87530f4e20dc1d983a50a7e0ddc029874d0ea61d3c957870d254e1fd404180810aea073406b85eb0bd24f0aab6c5b1016609aaab5c5eb0ae955a6a1a8574aacf16643a4556580220d3aab1c5030739558638087b0a5eb4bd494152e1876e03bc970555f8e9a4abc3fa47dd8fba1d4aaaec55700d6084aaadc533069555660459557802e033aaaac0990ea61c5c0635553877e4ad21aec53f06b94c2e239930aaaa301841b7554f8142167c1c7554d8132031aaa4c5392a91552e3c5872f02e1552621f927eaa8f16942e455458c2a0ac2aa1c44301251c5638a8750aa83184c320553f86ee14fc0298362a4930dcc29f9248aa7b152c1b7553b887a4e62a9cc045253954de02f820aa8fb173ca3e5535863a1a643a55415a82a4a0a203c50506da101aa99c1e503c60a42203c40708c954c637585850c0950de30e9436aa5f193415582f905ad54b634c86aa8c8700a49c28642aa5702fc0e48194aa5314e4963552785260a5413381ff0a2d19be325866eaa4b169c2e4543981b250e2a91c3b32111548636586d70c09547e325815308ad547624b8697260f1b8c0e59491260d527e0e880d7293e1392a8dc1cf2a3305c4395880309c9524e3719492aa2f1bb43465515839e01e4a22551381b60374014551182fe1a6418c550f8cc60bc2a86c1d109c9) (ReplayFast.packedGroup 6 0x40caadec123056d56ee1e09316ab7301841b6545da8ba0cfaadbc0392af9549e14d8574a51706ec9454643aa66190a80fd01f2a4d533626794cca88b073ca2240f5839e03d2a44c0e729114cae14d932aab2f00f4add44e18dbe1382abec3a52b2d55ae28d956aa78714949e154e9892e53a2a82c1cb2a0952663719498a8930734a2450b7896a42da776c5471dd9394e0938e52aacb00dc941554180725762063c51f018d53e601c95ca8b8314942e0543b81b250eaa08c183282151e62969478a99310d4aa054a78de60c9a407c031101d525611494c88eb700fc3ad484d86562132424c32b109120c60ef8830a8f300fc19f5421901608ac11c8f46a6fb11cc1cf53658cca52529acc5470a921b72976c5332a714ade2579420a40b193416c51e9814e028c149515da75652741de50bb8dd216ec853d37d2981426600f80110216033a83cc07d05f6539a782c6d70da618849ba4f018a0e13fc2c34ef180d20daa203c01902ba101a776c5a10a5e145a774c24901213b562a7836c9d8f1b5c26b816108c63b0e03281c29d6b08dc11e94f89d5315040fb4e999d320b0415f90989d3341cc16591e89d133a2490282cb20f13a2616082bf217539d61bc837522b9394e0de8e49a86e0ad2461c4d901c2070a460c8c11186145a431cac1027a2fb21f2c3e5093a429a3d0c2ab059d1c3e2ed85168e13075ca5346d5816211ec1cf45f789aa51e2236c179037617da1adc1cb032504d6373925c818f0dcc9ca40359d0a0cb426a84d90ab604d4aee87091cbe3ba423680350daa3bd40c6870f0f423b74aea839b2b6e3a6404a8efd03be0ed40638bcf17920d6c38847a188d20eac5e7470f89a6135c26a8bcd17e212545f94709aa5204d6742832d1daa135426c855b256e3b1c28f813508da39d4adc93650e12397c7448efd1dd23ad40ed803f0c1a1c3c3a4879f067e0e949908edc8e1f164c2cb92ed1db91c2609a95e71ce913063098412826b3b1c09a8e85256e147c01e83410f424a9c2608ed50aea3a241178ea88983179c206c4d309b20f5a1f3c29d02010e1e30a95a686c7185431d434d89fa559209ac135069a3b1c2148f00869b0d3420a8ec2869b04d420f8ec6826b04d420a84fd26b214e42608eec826b10541a684151d0a135c26a95bd24fe04d4ab2840c826b04d472484210daa394a09ac12f1e0e1054ae8833b1d12014c1bb8491065a3b540ed8521046a04f4abe88630e121c3c957881b2b6a0d8c2ba864b0dca0b2c16281350ce61bdc42187e508560f9c3a483871db93bb67788f0508423bb2778c42708363bc2adec4152b8656f477a84271e01570e77a841b1dd156ee20f95d8ab7311b41398e5eaad3135c26c95b2aacf1c3c3da5365887a56ea9a4c2dd05614c9e29b92c6a5db135426c80a907414ade1b98ec6a52307449484ee183be146cab34ed9892a38d276ac5410a7e3a1275dc6311c393ac600f814290bb014442e4ea5859e1dfc3c9446d88da56dc23695d51d2302dc13a4e4d823e050a70fc037072111b62368e1389a613542624b2b8a82014411481f6901f148497647378a424a0a36cc6150886567236ac4d309aa10fc25f446d9cea1b5477a846d1dba1cdcaeb86cf0db21a241d584d51dd211a46ef47379dea1b542368edd0756575c77c84d709aa1cdc780866b1dd211a44078e131ba6139426a8e1305e6200c39593491655384e0e78b2a901f134c26a8dda8e6f3c043368eba8e171c9c0ba43e98e6e0eea1adc3e906b61bda37fc51f06f208d42bb446d8dfe3b1a235c46d08d6203a37fc6d90daa1b3c3448ef51df2134c26c851f1c263c0437f866d1d76387c7488e4d04520144ae1870a9d23010c74482c11d6a56e408f84470291387e77c8e851d22387c7268ea504763aa2752c05306e6147c26984d90e170f64077870a9d0b135c26c8e9126ca3b5270fc0430486385e02f808e9c27108c78046ff9e02134c26a84230dfe111c7098e17092e387a37fc4d709aa0ce49938e8905823ad236ace851cea4a6477a8ea50daa3ac437f8ec3ab7a3ba237fc4170dfd3ac61d595bd0daa134c26a8ec308d21bfc6ed84a71bc13a96ade8ed91dc23b0420b83b109a613546e48dcb092e3742742ce751dea3be420a8445087a4adc74c8edd0b3e3a1476184692ad21f0c380959f2bce3ac2742c59f0756147c01c83430f3e1ea495887552ad23a141c88ea4abcf1854af2c11f05694ade222841504de3bf47638ef5065621343d186f90f521c643cf92b1076600e477c851b1dba02642cb838f01324adaaf1d3730ced57860a981cf0dc6577e9cf93aaa58b0c1c96244c189a6135426055dd887256f2aedc537275957661d38342abaf10ecadd55d589aa136405985b10741574e30a82b4aba3135426c839b0732003c27d834eab9f20f433b55b989ae1354adc55cd807e50541a155cb87620d0aae4cb570c5a2d52a75d4eb2b922d342578b50ab9312642518b568503036414055c7a78e4eaaae2c1c1036e14dca9c92c7021d4f1e9e385f4aa031a6ca80949aab87135c26c8ef91c9a0de41bb8ec71daa0dac1b495c1801a13e494e55bf84f207daaddc4d709aa56eaadec61326b156ee090840cab730ce499355b789aa13642d28398ab6701841b555978b2e51062929596a86750cca2055b1895619cc9b993aaa7cf01ac9f344e18996)))) (q (q (ReplayFast.packedGroup 6 0x5bce34c946aa91713440a8864d29155bc62669500addf03eca0d9448addb32541558ca4add71b9c27256e78f0a5b9ab74c6e32c715236268869905560544a4656e78f1e0b5413c8316adcb4e7c26f56b7826e0c1437396b72a3159660e68137017e5962b71c16305e13dfe3168f7ea75f1a640e786e309565114272942329261ffc0d193aeadc30eb47d356df826e5304257880310021cac98c816f03460d6ab6ec22d20915b6e373862d214d57ce27c824f2be65854b4e96d9ac1e3a641bb95c2a14f12bc85356d7826e04f45f54fb3ab8603dc7d98fc705823edaa45c2ab0d321b7ca459204adab1b9c0e7963509ca33ec69c8801104e18b434c86a6ada7073c2728801263204dca8c9445034603dc0c75501863e54029bcd37927555b460e781cd14355b3e3738c829d1308ec1168e88ac1b2fa4b1a8b989d133a24b069142aacf014ca9f95670101570e79895c2ad9b054cb5756cb8c5a1b7c394872f104e210cb64c6a70d7619cab63c62d0d5d5b160bf96aeabd315acaf452679a022e4c68284b30c62499ab40d6810f255b0e39788432be15b067a382c11ef534fe09b88629a07340c5dc8d3f02fe5ac2b5fc1b109151f4e3e983bcad7b054cb5692efa5de05d2aecc1cf2bb15aee844909506e642b2b5cc35126c95ab60a996acad6f068c4304f8fa22a08b47c756b582a24812b59c48d090e061c9a956b182a25abe09b87eaad5b0d4c3258456ad57209c41d478d839e1e32b54c6e909c95a9e0a88170ad4b1ba426e4e899d124122820c6e909c53a6674c90408fd7071c3f58170ad4712b49e956a1867a12cc09c908aa02706a41de4185a0260612b3dc56b2cf5442e1bc837722155a7e2b595d89033014c40c958ead3b011cb01569b8c9a0bfc33b55d98dd25764272569990724972b4bcfa50bd63e9aa37d46f02e14afe09381c2a4134afc0ba500782a2400e3749422a00348248039001074a400ab4ac5310a663e4ab49c7510eea0a9ab48cfad1f360eb478a4f9d8d9a4e8278bd6911f3a0e9c78b5691874a3e62b47c54506c95a361d2883ead174a0c3a88775053d56be7d395af24dd5a26018880f06ee014c97b5687acfe4a0ab42c151297d5a0e0b182eead031cac0b9567f8ea21dd4150567d826e5962b3dc6e50299566eacd874cacf3006404556778f3620cab3ac64d02a2027aa3cc03f28f159ceb02874ca51f0744272928f01f5568e2a295a2a05f497c81783a7247959c685682bf23f159be09382b4ac6758cc0875571824a1042a3cd41528f11c5601b95710e2a4a0ab36d203057e42e2b35c18128ea52a2b34cfa7246a0dd49255667826e3dfe36f81769e633c8479882bf1efd597eb2f8f2caccb4b641c75471a8e205ca0ccd657032f065c0cd8198acaf18b437087390e7a20f442a934b0d5e1aecb2b566380764a0ab30c4910e11597e15f8f7a82ef19e4421872f02e705dc0ce8172acbb068c0c9565b85520b3a7ffc2c11ffd596625794c126360662b2bc5eb0ce159561b680e7051d594eb1e806b0bc63b52000c001067d594611c821f2199593eb27830505f2275ab27ca4505ee27a2b26c3051905592e18289d2ac93592418282f915f5592669b82f716b13e1603382109e9f59247c282231e9d592611d822122a558862989620a243404c7ae50d58586435287bc0591d5141068909041058643dab23c4bd0e11591697582f0ac87445c7ed83a722515906565813716c958fe65b8cb915be58d464555cfab9e44a488b83a3227958f6035820e9e673ccc1118f46ac2f019cb0b561dac3a3d0a960c64d25825122b1dc77d0f0d1d5e2a08b2b0eae15d2ae1cf211e9556ae3189351827a42c27cbc62d2b853e5631695ab09c93aee316925c902718b475d41859f4a3e547c6413b9f2e3ebc1b98f9282274d4471e409f8c5a1b7c06b84d1039a19cc42188390e5e1f440d795350e9605c40ba83bb0226027c34b8137027601c40c286fc8f071e0c4095635839e58d2b1cc15128bd58d632681510dce58d2b1bc14120f958d627288031b4b1cac3c4883d240a05c4161867287cb2c845e28dad1b4a367409b83e4ac6707541eb56318d9a1b5c348562f8dbe18b4339562d801e005c047562ba26a088c86456298b86070ab13c05f00ba0bc2b12c6e72c47073c27256218d1a163ab0fc2c321fd587611090c8a17f40d416190beac371f4442152fd874a20da94bc151284507de94b81f68f671d743d992fc83e707cc14f56198bc60f6ab0bc2e3042158561e2806b06d950be89b85eb22691f36a1787cca237442c1d2911aac273d0c888837522391d66a1584e48b2b00bc79e44f78eb2165427b56118dce578ab07d271215a583616191f8ac1704dca8c560986a6115ab03c1710346063ab02c7db1061580e36d92b8abaf575c420560183a657ceaf995ff837e043a40cc819010157f63369272abf704dc9ffc1c727fd57e60928412abef1b3436b8688abc7578c27255f58e2e0faaaf9c4fb09f2572c08788c301be1792064c0c909c957c63268676ab9f573c88983a92219573e1d283af22490326401864d2b9d03160648003018957be0308fbaabdb4dcc27255eb812a030aaf4c6e50c9a17bc33b883d1059577606f828eabb32014aebc82f0bdd575614485e4aba3574488683ad1fa157461d983a51fa5572e0d881bb021d570e9209261074e) (q (ReplayFast.packedGroup 6 0xf44b0a87332ef65f1431d80cb019a02dc24880ef042a1b342e586d7030a4e84ba9969d05e60ac4be5824f0a1e5edca79804f2fda5ce4b0795c32bf64bdca178bc2ac2b153cb0a57f5afaa042c082873307ae0f1436b84c9098a537436681852fea5fde17993a0afeb033405b86cd2ea6093cbdb97b32e72019cbd984c50992124436d81c30bee11dc0a1844d0c4657ecbf9cbc52fe32f1c5e095b1176d5ecebd98b1cafab1b34bf481d52fa95fbe8fc85eb23f55fb658d8b20afd716ac13557e9abfe572c39981d32fcf230c1eb57e58e660f5abf1c5312ea95f862569416afbf14ccbaa57dd8a9e0da2affc1b32bfd01b606e815f00d95f1627c97c48403006c00b800d0402056c03655cfac1e5b64ae192f72b9e2c545db96b11a015f5e57f82ab16255e5e57f8b1329362d42b66cd3f02822d12b1fc6310c5a2d1a399c0ef042a1b342f397d7019a032c0e993a12ea60a9c17987770e1a0f5405b85d50bae03bc10a86db0b961b5c2fe8105049e5854b4e81e32f6e53cc027801900ce0abc0e181790e66548e0c295292db1340e88e8f4306ee44d2399d63f0e663684bcb96cd16391cce19084cb2f66073cb9c8d0301b21ccc39581712a46539abe6c3a528f15e5ebe68bf2ae73054c0a88d06a9e75ce4a794b1b96462c6c580979715dd5f6e0e397d9826e52cabebc6cd0bfa074cbeac10f01ba5d4cbe9d7b7049d5ece59097b316455f460f28274af971794be397caaf9f16ac13a57cd97ba2e245e08653173d5f2e2a8824eaf9314bcbaa57c78da61b6c36693592eaa5f1627d85e49adb06040bf8d6caf8712dc2518ddaaf6f1b4c36d86cd2f6d5f062d4839caf7f029405181c2af7b049c157501380ca0db222bc64b06a6404c22b57bb855651fabdcc4ad18b15ede9ab8212af6b175c1ec57b3aece2ac2bd8c5a9262d5ebe22484510c2618eab7dcc0d174630140a896faaf5b0de478957ab839e5ea61829720af4f04dcbbc57a58dc65972bd1c6230ce95dfebbf8726af434a1ca96579f947227d4bcec137038e1b7c3169772af37326464997798d2e128c0c09778ae4318b43739720a42b12640c09214af330c14b9f405d80ba05926c9c4b71b0d1e0e6c98d471b723434268831d0d321e8436f8782af2f1a6436f948eaf2b0aac83b57918dbe5e42a46c4d101e536466a28db51a16364418e948caf2704dc09e8b98af23071c09c862b2ee55e3e32695d6af1b212cb30952caf171ba4b054861895a2182bc4d4db2e462b0a3c6c2ff0f1936960a8864d1b495d2e0f7950aa93b0d4ca4e84e4ae17151c2c544df895204e40e6807909be5d2c40081a32e155276a4e940caf0f006c1b64147828e57c2bc2c1e304955e0e2018620af0308b47aa577f83021c1abbec1510f420aacb73877aaef7141428585e4aef3064c42bc85726955dde268977582a203cabb9c1510c9a5602bb8c2ed05d6057c10755df8dc6577abb1c6e3026e5d8abb7c15328dd1e360e796eb26e61e32bb6c06f02d91e36373878caed70fe4230576981ee5b7ab84c4b52e115d9e36f9766abaf1b9431685bb2bae19c2bb3c1cb2eb55d960bf9334abbf073c09e84a72bbd52f609b82ab02e252f490256c3ad8605c2bb1c4af2cb95d860f181e705d55d7e9b98674aebb4bac967565d838e4eac40188010e564c64b2e8170aeb712bc3169721ae424eaabacd5350d32212c3545757896a52cabaac5470b0d4bde01892f7101d5d4e18493a0aea30bfcb1a470f8bbe1c3ab5ec1cd2d795d3e36f862b0ce55d3617993a8ae9712a409c84df273b4e740b75749a11242541ba8f28ae8f42bc2f590acae8b075ca835743812642227e3c141017e3f1ab9ad7352d595d0690d920b07664012b9fc13d0c625602b05c151039e0bdcb05573d87f25cee230845d02c20db2b9cc339066a1172a2dc1e70672187c28b52bd8612518c0fd92bc8f1b1e34914945b2be13a2674495c2a73f0b0c87d5371839e04e49cf9370ae6f48641179102a23f447c1ba9114ae6b192c3f488390ced58ae0f281e32bb9459e8b3962aaa4700bc0405167845e085c8b34679a15e548c7df46758cf21acc33a573387f21172a10d421046e202ab98c353017e405aa2ac12f28a95ca63719728ae5f18ac354572d81da070ab91c62d0dce5c8a3c1c64d0f055cae32695f10556578c41c819d0f0a4812b94c4ab09b95c9e318862d18e15c96425934aae471374b90c803100220f441386732e3f1aec9a5571d876a4032b8dcdbb0c62367ab8cc6311bd95c5ea5e82d8ae2b5044a23d44728755c4e606963517495c4624781b908c95c3e09e8b6aae1b04f462c507982a241e2b72c1cf02a25b92b85d31906b5194e06c81590ca55c26354970790ae064a18bc699062d10c6258833d027a18cc21886ac8fcb12c419e813d0c665b24218c4310fca2152b64c4b10c661aba3e9c62d2d91194e1a986530fa55266258833d027a18cca4c8170ae0b1e2416c57038c5a56c2b80ce7522b15bfe11782171eb15bf60a996fb8dc6508ab0ad6152b72093a064c1cb01915be61169134ab631b7c25581cf29261aecad856f78476088411690cc8fc301e418280d7039a04f4318833d02e61c9c394872d0f921f84390943908620eac07d549988621f8439444e1839e138431586bb29315af603c96bca79f4f3c0b656f5826e3efaac0d5810ce5) (ReplayFast.packedGroup 6 0x2322064c6e7019207442728803107a57c4b6acafb05362b6a064c6e713a203244eb52f596b22ba414d89e881074bd404156cd95ca2d4c14d89e4ac17276c58f829b15bd57261fb84c4aaaf004c01080ce9fc73f7c13c8fe2a6f7405c1bb9024a02b17f480a50f7864e06cc17748c9919229a2823c00d2aad41061769599056940560fa83e09c0b38dc71e84af1811364654f8aa7095e2812464d79f14cd1fd609b87f48c0f2a54717829b19b907d630383d503e9231e36986d72e211eee38b80c283eb1b34ba981f484030dccac741f5a082080430381f50f76175c04285cb03a6231c55e8af916722cb4ae48b57161a193426886df2f99231e2eb86e729b65e2426e87ff0f1e231c08485fb04e9231e0e586e70da64ad49bd97eb2fca007cbad9797280605923ddcb5506ff2b045ae8365a9462c420fac6070bf6080404286070bae3b542f3808700de03bc10a86d30d9a172c0e993a1054e0bcc12487710ee64abc949874f0212041c13a9603256a5facbf2937b003e053c0b282af08a6500c46394d504fe0d940fa88c91c0a5b34311837b86e63a621b2cdb50dbe364213fcb9f1a6a5e9c69641f5a9aa07d4603862d1c0907d618f94d5038e05d4393872d0f0a1eeca78837f06f643dc0fa856104fe0d942688707030205fc6b44e058c9a2324339962f0d62339c6038d73026e5df2464c84310721cbc3c281732d6a04dc1558bae918f1314b7d8ed9026e381c85a8fc1208e146cab24783a41e48641b9920a8c0f1e0cb6a86cd2ea640543c185a101de08542e597e90bca14f48208e05157e2d6458f88c915ce231c57d8b5316760c8432684cb0dce072c06c95e309ca159c40187ff107a1f243a586730776181c2ce87490ee20a9a820c6cd2fed381610090152fd25dec3c197c9010e074c99d960b1c0a041c82096032c1d5fa680a86cd2fd22afc5a993a116b21b9c0e582f32eb62d6abf4c0e1202a08043c197c90b42021c0e996030b92582c29a8e052082583a80ad0150f065b561e897c5257f16842e45015a02a1e0c2da86cd257e4e84ba982f32daa5fc2be5d7631b71582e15882af2ef603847cb52bfa02a1b349d082f32d5d405636693a105e61e0c2da820100de1b342e590152ea64afcb05569f826e1a64bbe560b8dca582c2b58db517825e74685560bac1605cc09b8b89173e2ebc6038151055657c4b40c6992dce20e2b05c72f2d96210caf88d34a57f073cb4f92291a225d9c5c95015aea64052859c2ab095e5f6280ad60b180a34cc6b88e3b026e0aacb4095109f2f1b6c09192be8f070804043808501de085436697cb03a64e84ba9824904ea4decbf2956d2fd606fc00f9603055e05943c190b307a23b54bbd97c52a7218ec7cb82a716b22c7c5ad87732c1e3a64316874f20293e5ebf4960f0ad617ac5918f9716295fa65908afd16ba2c44598960f1d320aac2dd837323c142ce8598abf16b22d6c5878b530dbe138a859c6d31c0a4104a0184c529d6381a820c56b0bd62c7459196db1561381e859913b057e47fa702cb5515822d748208b108f07074c366827526f65fac00f82af029e4e84179806f01de172cbf983d11daa5decbe295390c765fbc15387730e9e3814b078e991c0e18b480a8783026e2f0a80ac56706e64464ab290149c0f302c6758e072fd235da702cc0919d235d4bf48e04afe7074c366827526f6053c9d082f300de5fbcb5794d52fe3300c71c979d1a615fbe13a97eb003e0abcaf957a7838e5e9abf6c64b0c5a54d441c866eafd30c740bf81c7026e1344bf4537b8db65facbf2937aafd30364a6557e5815e5faa3acc75906f95f2e08482009db33b64be557d5807e00ec84457cba95a38ea76cd4ad1bda52b476c4201840216840e982732b9657fc2fd88c32f955f3625b9758af6f04dcb2e57b38a9e0dc2bd1c3a7211d582e37481cf2c162f545d98c0d0d3252b4baac5bb2761582eb0597631a75587eb0f904aad9b5e8cb0756b38c2a0adab57ce3716b23024bb18e3c90c75b344315671883e55f2b00c53f2ad557cea179747057e5fba97bc05324cf00c497c47f5a112426c85790450a4e5f32399c0672f6d102e029805122b50f96182976684031ccc07782150db60f9419997df08160334082810b2a524b1c1a496030a025f141db83c524ce112c0929405009e0804159960f1d32570caf9853f0fea4bdc9579137102a55aa933c73307ca102c96397c507a21b5c06580cd0a020f14a7997df04aa0bcc27d95bb020a042ca9480b706661b4c24884c524ce061ca0282012c025eccb9c96aeac03095427e824f269257ca205c7332fd20f4420555cface244d2933c4c9098a10cc247440baf9e5f2a1f2c7330da61b3436b95cf2eaa5f1cbf184fd0a0203841e883c50782580406680cb021653ccb0193a12ea60bcc15897d508a25acc205969d2f660f9493395ab2c6a36628bdd17b04f24592beac0cd2c0602dc36d84910992131422684770386053cb4e97b32d5f57ec5e38bc50c5a5fc2b4ed6131d32570c1ba9615a46e0b048ed5601ac025d52ae7c73301de085436d86cd0dae58549e8969d016e0334065810502160f5c1e283c12c064e84ba982f3049e078cbdb94f3009e006403382af038606140bc97b32e72573cb5786232fe55a76aff95cb2d3a074c461569d8d9a58549e897e4ac2b5f54082810b2fea))) (q (ReplayFast.packedGroup 6 0x2e345f084e5293e35ac3ff838105e60bdc3c78327174606c40d98bb305da0aa49759305091e2ffa6b5c5d713fe2f8437181cf0b9613943ff87c9281a0d442eb8be1039e172c5e28079293a5bec9b28bf693ff073c4ff4d31981a35e40e78ded017e4eda694c3f717f9325608985d70bce07d410a82a70ee24abc64a8d2907ca27bc4fc80d90c5a0c1437381cf0b961b5cb75963510061ffc4f8883d0f920c2492e8675077a54fc9c74d298bae28dc5038a83026e036418286e7039e172c36b96eb2c6a54643ff8a47029e054c3e4830905da2a4c1de835125d653b264ac1cf0d9a07d436b8a05154e364409b97a505e6593c19381b328d232525fec5cb077a0eec1a88381118d2e1e02c81f893ff5da4b3e460780f205ca0e2c15324124972089c1f50da61b3436b811306120c9c9d481c5036206cc17682a925d627fc30392f52d9a1b9c80a8abf161e138c5ad46078c0e34a45c3829b18162ec4601862d0d32524c248849709162ff25c3cb89171e0c14b908491092e122c5c34d29a6d23022303cd291a6204dc6b58d6f1c7252ccbbc84910916181a6b5c3050dce5b4a698c29b060a04dc6988ce7194a18b475295109a630c1437296d29a53578c09b8d291aea381471e4d2985361ba465484e319d927fe4ff92f513a227644f596cd0c5a1a64257949293ff27fc64a8d29154a0f9454e49ff940a281c50083052e42124424b848b13fd34a664a86e5060a04dc6948491091634c45509779152934c6bb18499153534be52b83e514a134a6b2e8aa12966294264aca55154e3644bec4a3d896a4f7a089c0c903ea172c51e8113192a5b5418f864d05f234a455f8b0f16b60aac34c86df208134a6372829b202a2aac56e8aeb2d9a0aac34c95110e121e3c2489724992b07346b58c95174234e409b862d07ca5de46988d2f2c8e024c31e8d291f8e346264ac1cd05362de46448c99026e0c140bf979b07ca3254b238c8f096a595c99a4d6b8b960c7c17f864d2ac235ac6058bb10dbe58ee15586992d6a1e1c3c48791101a069c18c4d6b85fe073409b87bf1aee5e44b1a97791ac235bcb238d6a8f7f04dc0a882ff0f7d55860a8864d05fe07342e586e5053655845bd973f2c6a2e0c5c496472de22e1aab0c29b05fe0734ab097912c6a04dc31697792c761c242489657032605fc64f84bd194558ee17f8ca52dda1e84b1d96b4aac3054417f8cab026e1efe155817f01e65ad435f95610f0d044e97a81130f7e34da089c1cd2d020a6c60481131aea38f409b81d70556381670294b2ad03054417b8ca9171a33b415581372a2203cc3c986c32e0928f62e5964f2efa28f44f389d713a227644f586e5063e19341558699208354443c987910f1220440d59204947b5df4b27968113e2291c0e39041026e290cbbc8a412c8e024c31e95ab14795e7e2dd952cad3f2a845288a012d3e28c2b40c1512efa1934b27979f13de281c4f9962f05565a02bcfd79d297b071c0a894bd14ad5df697a8a45140a295455381c7026e0aaca5984910e123642badd7a128595c7e0d984eaa1070abc00c97cc9993035c06a8cc8819307d4aac80c904aa0c2406481f521055bce1848254abf7054cafd544b82a20534af881ed1086512c12756afae3e58bab2dc29b199d4bce5558aeb15ba4bcc56d55d98c7a42c2a82c1c7296d506625b8a70a76f12b4a0c538f8dce132cb75944529aa1ffc09b81a9034627ccb798a06a107411cbe95041839e1b9cbad9635148d2326256952a8feb209c352436586ca2b02399c6db0e664e3c10945ed80f2063c9db80fa819317f406486cd0fea0c9c0d981c5275202dc0fa86d70bda5b34af183051192338c6b78c031c7205fc09b862d0d32063cbbe87391a621dfcb2d82ec91930c1414d8b89194a339c09b817f031e595c25b8cc08bdb032436687f5064e071405b85ed20820c1446450418dce405455f8b0f16b605fc257869910ae541280ac29b15562b742718aea9193156c80a88c92f962f0a464c6e705365aa4b6988032f3e2e3a2f6c0c90d9a1fd419381b3038a4ea405b81f50dae4bd42f682f711920bb415490411aea38f46048e052fb1410614d8b8d2cfa33b2464d6490f7f0a6c64b45edad5e1ba414d96d3171903262fe86cd0fea0c9c0d993a903ea151c2ad85cb0dae5f8c2c385ed01920c144f389e513a227ac4ec86e509c5032606496cd14022a8409b862d1192420c3df82ec819313f482080c88bdb4bd45518a9f140a295455395d90bda138abe6c0ed1f2d5f26acc8692af3f20f43168674a8971cbca25568f80b25a3abc7c0410115218e4318ac1168a2d74588975783920aacbab56ef80f25bba8aec6e322b95e2e316863115155e260e89610ae23411c1b652f38c9a58bc0bf869905564bcc41c569d8dbe133cbf65607838e04dcb0355e399ca0a6c71b50158dce01e4a1281a9251d232655089e514865e7450040c9919203240e786e72bc619344f89767148d232697a8aa3140a2a7cbc58a448feb17f480a824905e6156c05b81f50b960c24384827309224e9cacc82af0d2623243fa92f52d3a2c3c5ad8abf02fe1a640e4885703295a7614d8ae115d65e3c56d47f584920854b8897c72fc60f041e2969d0fea2f0ab88c249042a0a6cbe397e307820f14b4e87f516f95a7e316969e91935f1cbf183c511925a74b0548c9ad3a) (q (ReplayFast.packedGroup 6 0x1ccc56188d515fe2c4c0e497d70a2e05fca668b4b2e7a024c31e8b472c7e58da399c8cd15822bf458885170392218c155817f2e7a53345a445eda5e62ba2271c5c70e650b3e1a982cf24b905c604f827f0226175c0fa85cb13a227544f489eb13be0c8426894d313ae0e044ec409f84fe044ca6987fd05e6138c0b885ed0e92175c2ea85d30b961b5c316809f172e2de45c996bd17362044b238b950e125cec1cc8b9d086a0e0c92d481197321f845ca409f8dbe0c7c326963b02a2193418f88e111ca027c5d547498bda05c4089827f29a6138c3fe82f3176a2e94326815105560b643c5872f28922f1a2f6c17109c6044c13f87fd05e6534c5c68c0d17462ecc0a882ab0d325b9c393811329a62e8c3fe82f328922f120b8c1130bae09fc27181710bda17ec08985d50bae1ff4179979d0dbe04dc0e6862d2b065de40fa94d303ae1f142e980c92fa21ccc40888cf0c0e341c4a687491a11233e393878f27e250b2408c5d50ba6252467b8cf50e93145cb2384030c7a3c122f6d4d30e92035c3fe82f329a617b23e2c2af003e420a2f6c137039a1f1467f8d1d1a2205fc05f85ec8f8b07343df8d571a9602fcb7747499a461efc6ae41718226175c13f94d30ffa0bcc2718749026e1f142688137039a05c40a88d0f1a3601e405f84b728e105c60e680f302e2355439480bf096e4faa3e2c1cd199636546908d5b0f0301e43bdc1510d320aac0b696e70e4d1d2609b8e091a765ddc6bc44e3822609fc3fe82f329a6175c0fa85cb09c628144f78a0713f227c44f983212915138e08985fb03ea044c2eb827f29a6138c0e387fd05e6075c2ea85d301921b5cbe887450dbe1ccc31681372f3a5de4ac1887d148228fc28b84032c8e101c31e82af1e091cce2ea858104ea5f94bf5873325b6093a3a2d4bd148d138e0e38a35154e2a045228a5506420364268815102fe138615581af0f2e54421abc63b089909fe08985d703ea0d5c13f8b5513ca2af459c8ae519920724268832116ae2af436986cd0b961b5c586817f0d320e0457c8309064e51ac0d881b310960bb49a592eb0922122ca7543818d321b7c32682ab10221e44a8842cfac36503213fc11306ae0e042eb8cc909c2138c36685cb0dae09fc5ee8b8911fe23ec19082cf173e0c2419381b305da4bac1b292cf17e50d96182864b02a6027a167c3050bae2f7447d88ff0b9659d213fc11306ae0e042eb8cc909c2138c182811306ae0e0427085d71992138c36f81cd0d9a172c36b8365026e18b4ac1827f06120c9c0d982ed05524bac16787810ef61f443c783bd2a220d44a768d6684ff044c1ab838109c2175c66484e30dbe07341b281370c5a560c26886d70e8a09fc6958cf901e6053c23083f7012618f4ad58d268e8b073409b97790dbe18b4ac186d30dae5e443df87451abe359c6b481b907ee122c5fe84910f96354498c93cc8e8b073409b97790dbe18b4ac197910f7e357c6b393431ad10d9636f81cd0d9a1b4c09b862d2b065de46fb8df90e8a347c184832725a606c415492eb06ca35623a2c7bf1ab1138e0e68c0509c604dc36986cd0dae0bcc17b83271a6606c40d98d7105da0aa497594b30922128c2458e3089c7175c70084d10d9a04dc0e686d709c60c2419381b31ae20bb40bf869901e60aa4975831902a652cc3cb8e2909461f445fe8e3089c7175c70084d1026e34cc0a880f31ae113862eb8e3b180e380c18284d109c204dc1828d3502a203cc6b944e19c06134460386cd026e1b5c1848327036635cc17680f325d6054c9678e2a87030d5c0fa8a9f1542280436f8305026e18b40e397792b062a5454683812d3e290a1c0c1c7026e1b343698309064e4b4c0d882a925d634bc1b2d4b30922122a1abc11309c22fc41ab83650dc61b342eb86d30b961b5c2718ab50c5a5434a4f874510020e0417982f9104e0c9c55681b103662abc176869925d61aa424794ea8e8b18b406b86e30b96543440187ff107a1f2409a962f077a2ae43268351155a0c24317d4ed0b3b4bac96944e38dc61b3436985cb0dae53043ff87c90c5a138ca8e8b0501ae0eec1c0976705e60be419381b103662c2c57682ed25d6123a1abcbf10d9a044c2eb85e70da6172c36b8ac316ba2bac59e86e706420354a86949f06ae1ffc1c082f305f21e3c193859d15fd0d5e37388cf11a61b3410a86d30b961b5ca86949f0ffe0e043c7835715fe0c24193859d836206cc58982ed05524bac982848f16a10d5e373950d0ffe1f241de8803107a527c265864d2be21d2c339853f0b3a189c31787490e8a2054ac7835706ee4a3c05e80bf01721c0c3e2815524292fc60fa89d113d227ac37384e313b1138664a8d311ad61b9c0e786cd0226175c06486d30b961b5cb7588030ffe200441e87690f92209c1f283050c5a58d492e8d6f01ae527c1de838106a213841848327036206ccb9082ed0922125c975848d29da2fc2270c1cf2dd61ffc3e486e7100620f4182862d24ba2e6cb9084e1092e2e646948b9c9adf18b492e85cb0dae2e045cb8bdb01aa0c24b4181ed050a1f4c12b93bc9ad734c43738c95039e1b3408985d70da6172c36b96eb1ad61ffc5f1878f293e0c141c0971306120c9c0d881b3176a0bb415492eb260a123c6004d6b9a621b9c64a83052da534c664a81cf0d9a044c2eb86d30b961b5c69886e313fe) (ReplayFast.packedGroup 6 0xa441498063048a1534b3a830b04215b4e9d49021176e27dc5ea97452daa2d9a337c55b05e61764334967525760a440df80e7256a3eec8108bd70d321b7c9a58851107a19c4337864508c62f32adbc5b50922179c2bf858104ea095c95a90211a9a105425e81e92b6e2ea45ea8bcf0d324d2c0c19287063556de4118a4b1a9e35540e49779026e2c0a411c17f0d3250b4b4f87971bbe29d439e87bd03920654adb880883d331942df88230f4e20fc42681e91fb935362ad84911a9a5b9c24882f32da62f5c5ea86992dd719d4b55d6ab26955b9e6198a4b1a7a5b5603d8ee91f515b4e0a096cd812642c2b4fc6df0d3250b494386a89a9b37445e58d4d1b9e59c634c942d250e4d2a92dc6f32752176426985e723d209b482380cf052200ac02382450a9a0844172830b0dba59d499b847508f2499492d96712161594e37985e72d3e4e341e796cd09f614cc29891ab21e2474c01f941d2ca612f420a83992afa46eab66c6f32d3e4e349d485d909a6471c34296b50c755a8e52c8c4500ee2c52b4fd3a90bb2134c379826f05220a4c03181bb037e171c8e396a32d6a18ecba2969f04215ad6308860f0db95a8e0eb84d306160b9431d861127115a7e269850526ae1904b41d64726715a061378290aceb09149bb5653a7521bcc9c691c72c8b1a1431e541d8de65072a48c6e3094e18cc34c949109b90a0e06c8282ac7b17440f78846ac771b0433b56378a5e161ab1ac6570caa145ab0dc26d27b157b633293b6a01f075480755e38cb21a22aeac6ef274153160e694c4a00701f480155c78dd254327e6c2c31f9956ee32c8462ab233d9c8e18379234531b66368c48aae30da4bee95618aa61b72a34d4690b1d54662a6824aaa035c9ca3c54bda6724d62a4fd3e7052a178cbee54938dda13aaa45d53300524e1402f8294a8f331bc3198c86a2a7085c1159152a8e3004c00d808c89831144260844891ff1b9447f546bad561a9aa34c24b0a9a161aa0bc5050b0d50362b5867699f333e48d153f18a125e1a9f5c50520254f7e030808c98db31bc2b58c6ca79b012c1a453c98b5a0e629e3c6d30d9218129ded75d25a5277e37289dea76f058c9b292cf226259129cec6c90da21a2201ac0351df14e3e2a5858aa6d314bc28185a3265a16229a6c22d24114cd602985eb0a3608ec29f83772b214c1637481cb2b8d11c61c185cd0dc216ec24f86970bde20cc3de87d108e24bd60d283baa5e749c41bb924ca54714dc2e4528f8ade17c22c8c29b0b2136462d58d909a4714b46914af38b6a2bca927c65d2ed548f617f96b4a4571974b9952158ba25032203c65d080d48262939564a2d71994b4151318aae58f2867c5a92b7511ae266846a87d313441f450cd8a5e4a8a55dcabb2d5142de2a89652972f0f1476a45f98bf22e5a841c59f269941369189023074e4952820c1cf273940560088019011d402e2a385330b15402623b818a9f5b004c00d808e9f2b43a48e1821d22953d6e87491c705964192799c5372a71347e02f8d1e9e0b06e424547a38ff21e8a763c4a1095a384267fccff20993a9637295829c6b0604a664e2981be043a702c55104191d9e2cf87671061356e37493c90be52eae6ad8baa9c07572caff97e69b231544aea4d739ec2466411491489adf3db411a90ee9a5f34bc8b5914104363eb2697cd2f1e9208747ad4d2f846a34ba6b5d19923220de47b04d6980fa05d26b3c37906ea493a6aec5710ade386a6add6f72dfe3cca6acc529228534c67a18fa905963ca2697d0cf04524502695c2311e9934a611e822504624332691c5250a3e4502690c5210a4e14b491e4d1f8aa2083a683d1d3085241aa67fc41f226133e68e3842920c933de0238437273133d67b582331e6d332e20e957c99933d9c8a58c95843643a25fed1af23460dd47b34bf1a35e3d9c1bb91c297573d9c5ced1c30452452a5cdc1cb282d2e5e2a38b518a5e162a5a4cf6721d208d48e14b3d9f06440c10d915096130da476a88fb161211dc7634b378ae215bc6f44b1ba08a05ac8814b099daa23ec00c8410960b00ec7924af78a561c52579c52526512bb68d791a306e6470a55dc6e9278d290624c8dc8947f0bfcbb949dfad5215ac9e348ff8ad617d247dc6d70a9e5cecbee48e58db655c21adc18109320d6a470cfed238643a48b985210e29234e2969478919f465c8e1866d238d218e095844c909f1a640bf87ce902351dc6b687cfae0e1aaa3e2cd6d285a0c6c34d8e348f33050c2244749a9821e64a164733a68613121fec3fd09911b1e3bf87a08bdb3e2407b900889c71b9c7ca438189564eaa09ac6e72bda04d2167c375201909fe2d483c1073107d636d85ab04d65f9405581c282e348140d18318819307440644129a0520eb492d4113a01604a442783b5076248aa064c0bf2d45027e08985fb02e2044c13f809f29a61ff417981f50192075c27185ed01aa0c842eb87c50baa174c2e586d72fa21ccc3a486df07022ad44548ab1155a2abc268862d0a2e193434c82cf2a021b1c55c8abb0f9e100c5fe43818dae174c2ea85d7064203543a487330b96204443188bb116a0e0445848638bae17542e985cb0dae145cb9e80930c7a3c1420184c7216e2cd457a8b07070313441c048118c5a1b7c1908b1b102213441678b0907022bda408caf3160a2cdc26783808e93))))) (q (q (q (ReplayFast.packedGroup 6 0x442c88f41958de6134c2ec93a900e64e3413782910c160f3c14980e70656171c2e28273032a0f547cf807f2a6607849d4869b186210045658b6518aa3114507830b039a04dc25b94b518411a6e0488679adb20d2c0c2460ba86e4d22195c55706d9078604893a90d361de4188820705ba404c79086790696024c20a96c10a3a08bc79e8f091e723d0479f8f35065655040f0860b0a7e420a34dd3a90d361de618585152c6a1a2234dc69b00fa01ec4f4862d13d51dde7a38f3d06e63cfa34dd36b0c5a29a403b8b228cf33cdc1608f5e8cdf054409b80bf27fd11be8b38f9488131984231440198a60c6e3168c54830740fc16190f481c7140c27d858c80e717649d483cf104617fc38483d51f3e01fca9984d30de6179c23780e300e608541249531048a0c242bd858125760a4412b826d03060a96a1b82b0830703442488277054a0c6c04984bd080214a40c14401a652060a18dc1bf0376013418d84c7136a4e1428b840902590c6e9b7844d270a100428b42a5a75a0a9487482a10ee24a4c88e95a321910a96295925a80e717649d481d708de1bcc1e788230bfe1c241ea8f9f00fe134c2f3831b274e14cc1a3929d04ea12f400780111c92062c94d87090a660d1c25e8433253a4eb49d392ed01c64ea4179827701a206fc143845f0cde01cc291852b226d01ce0608f0724b601cc52f82a520720b0c86e42a581ee3f347d94073a1d20a943b887770ef24ac438b88252c3e3f540399122854b0a9403d82a08cdf0c2ca87858c88df13ec13396d486371bcc2ec93a903ae0f3c41185ff0e123e7c03f827709a6179c18d85c30a9a11bc26386790386039c14382112daa09d418585190f3a024c71a961317fa19bc69846798a9a170c23b847d08be1b7499682e526ee13f4333446fa752170c38481d709a612f42378265050e070c0c5811d024a1132237c54d05265b54073933704220b9436e431b8bb20f3c07193a910461c2424885ff07aa3e7c03f82770bce4aec14880d10376095c13689250a3213f42bf8679097a060e18d862d28ee060c8db8a751aaa377ca168d6d29621e5c09787bd089a0f8c23741838d3638345f08bff03062eca34dca9915022954502941128ce1f1218dcdaf17c6383454d8a5715061a6c0c0831a97c72ed46008be30d36060e0c1831ba822519c18d4e0d839202fc70682cb032e1cec39080fb0cde03fa706d5d11fb536be5eb8de114ee355c0e4817f0d360c6c3cb873d0f7a064ca2a846e8cf336bc31997191c6a0cf43198e0d03ae134ca80863100f6303433c8141017e51647dc4e0daf162a9a6d7cfdd1b5e5e2c5444df382fe50b4a39952a9b5f38d4a80807b1dd219e6b0982cb05823ddcaf28678924b17641e780e327521c241ea8f9f00fe54cc2698daf098e37cc185932d0af23ba4049869d08ea4e0c28b82b113062494447807b2b8537ce38486f3098e0f542ec829104da095c95d81bf0376075c1e78823092217fc7cf807f09a6163428293590a9211d42318e351c1a37cc9c195e528b2584c3189479154e0b0403d8f769be72fbc6e88e0f15165cc46f94e0d8c663f743168a891ac637c47068bed29620d4c05f82cb2236406271ad71b0c6618b46ce4daf87aa1bcc2ec829104ae4aec0df80d1079e4ea4411870909223e7c03f827709a612f46d794bd0b1936be17986f30bce0c2c99695bb1dd21a84a1b8617089a04bcadb94cd14be352c6888b231b4e36bc5e3831d0556073471a55b7ac2614ac1608f770cde461aa66ca5f2b6e5334a58962996ca01dc55854b1839252c2a66cc3100ee2c02a58c17f296250b252fca4914c227d452f89db14720c740c181c705565332adbd5b715622c0457781c9296956de0e6973902da1c9c396878f0e4203ecadb942d017e34f2adbcb93174e526c5df49b5936a26dc31889ce936b18cc31689b4a53758a495d508fa16a423c1d190a081c74ad4071839ca4b7570c16582c10cde4172928c0772b8546de3168bd4a043472c8db83ad1fdd185e30d86170db93f766e8862d1b9d3e7e9d485d909a61bccb5a8f9f0d0a4e8a7cfc6f309a61764b5a93a9271a14d499d86410cfa1c2436e84bd0b461a8203fc6f300fe4e34139902904ee594c03f91390bce04c493847138a6e4a720cac55f256a038e07182928263387c117967e80ff0654b2993a90bb2179c2ff83cf07aa208c928807f228a04c47748fb0826309dc2f3852d0cdd01fe19693a904ee490497693a70a663e7c81996d50696014c01680f7256a42f493091450132076c11682a10ee21ddc37b870d026201fa0cac195079e594c9d485d904ee179c810929b22325b5497693a706964ad47cf8fdd1e0e44ac07b83eb054a1dcc3895021832a0f54b2993a904ee179c293866f1dd23e7eb4a8f9301824a72337c0310cdd065637983cf07aa075c0ca84ea90473eec2a5901300d64aea337c22d2d0d07a62a68210832b496c24896532752176413b85e72b6e5b5412b92b50cde06548108d3d14963ba458180791f51065681084912752134c0bf81e910464cb4774869506361e5c39e8d4d032a064c0a08039109a55f43d48f9f22561d549a64d4d838e07244ee4823892229d46f681c9285a1e5c39e97651b9e12f441141e9892219a4b4f85bf104a1de415082151a9a10540f4466f8bb24ea4b6a92b520425b4c3378ba8adab) (ReplayFast.packedGroup 6 0x27840398ae3052e2c6403d84d30dde4ea498a8af5160e07bc1558f4d1ebe381430541dd833a2d143778ab7001627840e488bf04b62d040eb8b0702fe541c568829d27524c541798af5168e0aac37086992a221e4c3cb878f0ebe1e2439e884b28fe2cfc32c84eb09224c440c981332a5a4aa435480b9017a16dc31182cb0c521a240ee855b047d096e55b8b4729462c1a0cecab7168e2c1c316817f0d321b7c55b800b13c20724b4a92c3017e2c9a005cab703a6002c5a28b472d2a067480794a716822d0c31690bb164d06760ce8b4700162d141848af502e22c1a0cec19d00162d145a386df2d2a2b441428b430de64e84179862d06222c1c34c934b10a220f412d85711631096e12d8670850b2b440ce8ae300162d142b6829905ae2d0414293a885af067457185cf168e5a549828ab6850b2b440ce8ae30532002c5a285cf168e1b7cb4a963f0c7a0c447568b072eb2096e322864b276e2cfa0cec00b168a2d1c36f9695050a095c06f93c12bba0a4c3168b350b962c1c26881712eb22bd43258b3f02af0cac9b24155858643c2005cb472a122b44377828504ae074c55b88bf117a5a5498a8327160e2bd4179817f0d320aac18c87930f1e1e244258b272da62d0c9ec8ae304b207bc12d82d705aa1acc3278651033a055c0aa92a90e8e52cc09f800aada71b84bcf56718de64e82142cb472d2a0a140e98ab7262a2c1cb388b44850b2d1c1428b432da65a543708b072a5a16ec59356d3956e212c3c7942d160d5a5655b8491095e1c245a042858de64e841798af5156e2c1ca16817105561e4c3ca8b450f121db4a848ad1050a2b8c03994a316810a160f782d505ae06a43608284ad03037caee8293038617847c2567f89f21414320566b81aa173c42394130201452610c821b1ec134ae6959148aca70c2c32d8690abeb140c28582b52ee156de180830518c53f767ee86332e31568e2d2839eab371b44232557b8a1214042c351e3a99a5f42848c07f23c60afc8484d59a222147c6ac552b8a3e14a493845898a0613ec2c451f5a3ea488aa66c50f0a021722a5ec50d09fe1722a58c4f906dd529628184fb0b0d51e69b2913122d551de37885d90db951d62c286eb061a1a42a39c65b05d951b69ba8604a8cf149cac99208a8b357d43a945758a8215d2a2ad2ab00860522329c5d10ca55076379858ea66b2f2c6e884af1b95491607b9334a3eb493420e9244a0eb47d483e841d20e947d6214841f23e9504629b9546992b0f6403983da830f0124067412d830e04b2276c221192907dea0884ef09da07dc1305411a506501c3a684f30fb609828f8c521046a203ca1a91f0a80f566c94153ff95aa04dc5b9417185f20aac326869902e220e4b1753fd8de618120b8c7850f1e05c2363c2ab2a2205043638792a7a744c4075832aa60f12bc98346b998ca1b7c63181b30dc6317c98a86b918454ed60d98326a6d7196422e46b98dc231841ea8a110d72035c62b83cf18c21b8463246b9942231140488acd00f2073435c86b7029e4dac17b964728922d9cbbf8c5ca6d72b34b8680931e514d8e31b86350a2d3c662f086dc9e133c3478c82c11e114be60e593d2a0e3152c1b44189831241c2698c0411a614b162858640a58751d435452c1848e163a940c56b1ded496e182979ca4571bb431e51b7978204dc58e51678d3a145c1c9848ca23f06d4a5346c38ae21b0a88dc67d0db9442e2a59550903b20743824a3d896a51b451e50838a720d1a79fc3370a6a3cfa838c187005140667ca8ef29d63003c758439787ee48aca6e845f0da219840dc928d0a2e0e5c2474ffb85fe4b027e6c1bb091d1a7634e869f0a2d1b0e03e86c29f67012c1a746c3860e1b0a6d6c5291b591b0e36181a103561adc9614f9f8a92197428b438b80920e2a001c4d1099a000a790cf211d0d3e562138e729e7f169428b4f3985963a1a3eec7dd1ad93cd61398e5c8b3f134426680a10b3e0cba3fbc3890fee12e2790c2cb1ce53ba637595e29c1f1bb4af1438b8152033a001c7af255e1f043cf838b00060cfa600c4d1099a3002706c4231de536be21b93628973133426584b89b5b10741a093b51adb1334267860907d934c60548028907f1334267841d0c1234c441f44b98d4612e2698d3b507d90e2626884cd0b2e0e221aec4d1099e0d72600c09907152f8e9da8a9a8977063425d4a9b899a133c08a83ee95330e2c3fbd2b10fed2a26957953e94bf014c1af41f18a5a07c2492c031019e03bc97c476783be1d9a412c5352af51f1632d86dc85b7191436b82db03da0a523bcc5c5280d1d160e6807725890fc605983f08d37116c46143e987a6037c95d832b80d60caa0cac57f0af2145a0c1d281042501fe0c182cb058241c2039c5d927521bcc0ca830f29120c24039938d079e0f542da8f9f00fe0bcc139941d0ef21d1434d83e88d6b01e4337c1cd026e02fc0cb87390e761cac39094a487d3124471a84bd0cde343c5e28b211b0e36546dd8dad063e05440e480bf01ae0e0c0c0966b0d6a0fa2337c62d178e2c8c688866f1b111d163a2849113d228145538a751502071c09b8633151212f454c86970706060440493fd03251d1631689eb0e8a281a3bcc32b2d011dde806901706e6409234dc6f3271a1764137829104860614aed8f5b1a6203dc9bd44019fae0b047fd41e18eee)) (q (ReplayFast.packedGroup 6 0xcac9e0855703c655a419a810d0386099c0c5848308061b7428b853b064a319a7e4c46f0656088c13793c08e671ccc2644dffa09a40941d5925698cf4f9cae992d29833074c98a42238446024245ec3bf0abd1d6630b841088a75c6c63e4223a26201bc1a882231fc2114c45e83d308de30646338dff0dce58944008fc9104e1d6462a84ab0b765b1a7e4d64d27fe51126ffcc67039e321cb6f8b748eb31d642b581cf06fa50ac56c4c19959a31846318c19188922f6030808f202a088c89895692b660db476a84f90a0637fc2e488bc98cf2b2c56a8ad7245e2aa260cc1cf0eb11f362a986652aa1114e60c8223226201bc1a8965108a6320463f8c4f0dbe1f3462f83d318fa15ac2e785bb06fa59dc2f747cd989e31fc80a956900c201bc1a895b31daa319c3e68c7d1bff1bcc86293a08f9b15ac3e64453a262088cb288c1900c2023c02290150f3a3f84ab4806f06a2430c22982991f9256cc76a90c51c6e36c46ff85710f9b1f3490a50c58de64e1a7e4cfc907a60efc8628de29833018404780450f3a3f8411191312ca230647e490c322da33041df90c5874e43128b6ccb719ca15c41b6850509f2339c672863b0c5a450c10b916caca3405403095690dea4ea41e895b31daa4e1e1888e49231d48be0e587598dd215ac3ac515f96ca528c618515396c62ddc0b88b60a21f30c40b88c5497cf15c43ac4495892a12b42528be69fc3088c2c783d32bdd088e11195d48ee3500c26242239fc2088c9c7852f0ee204240308b972ad21a1c36e962d218350c413a4fe184461bbc7f090c0a1eb12bc0e593b0a183042437787712ad209d4b899718a14f30a46408c3d16e2404615581c7096e5f627f0d62d0ee201845cb956928621b723b8c5530cb25542229d1532ca243021c7c4750d41088e084810d00c22e5c07791312ad2179c1e986eb07aa57bc89795b306da4e1ca9c86050a0a4c5436e808f2c5a405401580430abe0adc99c8ee908ce16d422986230c8210541fb9343089212443b8822318ca317c5b386b9214d088e11190c51f920264061871125621f541c784f507d91dc63b890c3218a0e9c7e4cfc9042e5b9a7e4cfe1045e3f223b8c2a70ee21dcc3ea874f20225c848af83a71fbd4046808922f21ea567c887522fa506387c27883ed245d404680883911fa15c860f89123074e3f52a15d42b2e51424623f844e80ff01fc848571b94360a6c60c5719a4721a22b89c5a10b461b72b86d7bf2e592b16562829b13a5561e27c9586a82b14b4a0a56fba7fe5beab83d0b12e0b41141609076adff5b5c0a08abeadf73efc85681312089445ea4197c1222d55e627d9578a22f4ad4148511587f6348e0ae95029a43348469191170a364452b78c4150991505601f941506815bbe89a866d227157f6afe926eaca71bbcb295693a9064ad260dcc1b0536287a8b4d0af085249ca8b1c755250544be2a9865906e1431eb4992088447431c1118217225e44eca649142a18f431c117916322d253248b650c7a1a2431ca6490caaddb11cc262516189921314239844c87ff0ffc26451598132030a861d1592186088c88a5159845e085c8ac50c5a18a08bc10b9160a18b449c11190c4adcf088c7ec56e381c2036c1ce56d5a2a209e48bb56958072147c2a0945ca183454c8608223220d454e1179152ad13176404f551f847208ac89a52ef82a64bbca8f55e98bae5ecaac4c6ed0cb21a42a96c0df052902ee1a480bb068d540e32c8460a8ff4d8caf1518f8cca5b8a88cd18f057e41b2848d091223107762b581dca8c70aaca4d950328fd424e849953ea87b4b4c1094b45886a2d12922c02d248950362d68479073d4f261df832aa67f15fcb1a532b87e24f041cd40ad815a0f0c1cd53058a0a13f42c352c588f24f22954c211269e018c14940098766476c1da800920ee4f3422091f6a3e711049e650bbab420efc94e800d001e558c1b64b47877e0db2004c3b523ee002421f90fb059647f2004c00900220d22004d2c521762d1c037812f0b6a02dc9dd834721060d2400491f2a17742ec1d683b525514b1685d83ad076a4aa48f98421210647f2954d1eb168247da85dc4fd068d3ab61db95b4968f515c7bb4b458c262d062398410967f07ec14a4b358c965032583c1512b1248f257ac1c9017e4caa55bc2ff2bd122fe27d92c4917b003c02093f28e8f08d4b444651a67e18ea327c43f0c7918a629785ff0b91135e13c8b2a86ff141427e858c806b00d4b5a428589ae50f211fc23f050a2b043ff878f06fe18a44f480df0526095c5ae942d162118a65ae823f16aa1b8c0e88b110d3218a43ff88010f1e4c644138ac1095e05fca88819305861aa2314c23f050b2d5456094c116b908fe11f8b5d00e60a12305d437056d08fe11f89e916ba182c0398b588c171b8414e8ad7257a2c445608afd055654443c7978c847f01cc5ac837f01be0a4c12b8b5d16622c44560823f285a4a1cb69437f8b9617645ac837f16aa075c5888b5d15822cc434c86e1047e16ec355884b10a61e3c41795110bde0aac57e946315ae15bc59045b789fa172216bc17f06290a165ac85bb1661096e228937d089908fe5ae84b71581067e21f81038a720d3a07ec0fd033e040a0eec6e92e55002e005825b1681002e0ce8b4503ae002ca838ad08017002c0ee8b43033a2d140eb82150122) (q (ReplayFast.packedGroup 6 0x22340c284ff0a0e2244160863f1f51222619a83750a220b4401382b723ca0cdc92180330666061427f850711122244160924d0c7f1a142c3863f2b1a179c20a957d2cd12226168888891230cd4448837523ca483c169915a91233ddc7c182d31ea9223e32d9474911b00cc01f8f4289db43a427691970a22009c15c82b5230d222600e85071103056410944ed9ece0ccc19a8bfd09da22048c38309129a0aac4b048818a22009c18482b689db007427f8507123a43a427682350462452c8e1919726ee56b4342887590ea461a43ec52525f921d616091c68ecf587410b978089c33e347cc83a51f4d113e29692828773468c46990e886b3468c1d291b486af468c1d391b483831b44364868c836f15145c3419d86660ce40c9d383246e42c420f926482b3056400a81d3003a141c0c99507262a0844aee826d011e4c020c9c015004e050c28882b522da13fc1998335067218ec0ce89ab1212273c4bb88cd063a05fc0e381370326256415594b705ee05448398491089e06da0c9d16d1356144427f863b066a0ce4a7692bd1376064c0a98e9926de06de268851109fe18ec19b89b521460ee4a37419d8a2213fc31d8015004e050c0db819d11e656ac454419d936a144427f863b066a0ce40ce897b12ce22d436f8141060a071cac188f929da25a20cec511004e0ad40ce81c112d623520e0c17f038e04dc83e82ab12a2257434c86df252106760bf831d0a22009c15a916d04ee0cd419b833929da3a640ce8305038e04dc8518e79038226b44de83b92edd070609b81c7060a05fc34c86df2522560c4d7419d866601fc19a8e990a2213fc28683290a0e0cdc19c88d51176067446084b5028241d467f83592d3e42a4851860d0a5a1d9a0dbc51109fe18ec00a802702864dba0c9c301060a24c20acc1b702b2064c0e084e122da14441688027056e00742838357042221d443cd3a907bd21d646c8015004e141c4549361028601dc5d593132b850d5e0e084e1120a144401384ff0666005419c887505e60c3c48488a90286193437281cd02a25cfc1ab88f290eb070427089052752240437493a9120222a40a8945f11d5138616885d900e6138448088d911525d4448495072a6206d4137939689c30074283821504224aec0da94a7002a144401382b7038222a49b08311028601dc5d586852b850f9e0e6807707cd064e0ac8193036d119639088052755064e45488e70a22009c15a88df1f92242446f8335067253b4486830509221a6436f862d2696214441e925d11ed05660db81c1092245b42888027002a0cd419c81c902b2138415a814310ea21e44a7894909a2035c09b831d02fe1a640c987350e7a1c1c42a814f02a64d2c4a989590cb2119243cc511004e0ad40e4916d09fe0cd419c94ed257a3f249b0863b10f201dc9b68923122a249c18284d101ae0c740bf81372edd21e600a80270286144415a95c290eb144427f895d257a3f249b089350c764942438c0b727a913860ac81c122da009c28882d1056e13844d6897b09a24e1a270c15103921244270813705ee21c40cb80bf12c521c639c872b02da01e44b0451582a20c7c9fd94c289c3072424894b682b307048b6815901ae22ea0acc1c10922056445892bd26c222d40bf88d50d320724288802709fe005415a81431f92233431d86df0c5a570c96180f7223243c20acd16d09c205640bf88b489c3134445d4159863e072446a88b509c2144427f850d0a0e0cd419c814f02b2117c46041c18a2a2264039889d22da223443a8881114a05fc0e086e110f2223c94881c710e121e625e888927c6225228ac875114a528c440446d82fe530a0e0c699114906de23681b7114225bc0e08871257a21e41838335067253b4448815300e6226437380270666005443a93710f32223a0e0c8a5036e228443e8171110106de4b785d90a2214340db899d061e21e49b0851525762eac0dd81c1290a1a84996499d92de06dc2ec801d0a0e529c0da9397257608441379530836f1bcc2ec85110a1a196c98a81b1036e521435086dc92df45b438483dc92d705c4458446d80460054067846c91f3252445a89772f3a25ea477d13f21fa0af48824401880240b2236d3d311de16d4a5e85d900e609bc2369397121a06eca4288f888db0724236897b12de53a44ce896b02f25212236d16d08da269ca1589ac88db05fc05f81c9066e26744e384b725661a6480e873507061e3c4df846d2909267605f81c92fc123be9e985b511de52f44d1807312c62674a15c69921e94f4e1998337022623bc4b189a329461c244ce53bf836a4e5a9c3c2ab121a009c00a88d50286054409b82f701e6417247cc90111f20744a7449b3a70e12d425789b2a70f23cc2538900a56702fc9ea5291828218ccb84522f817e4a428b6c5e3066a0cdc07583cca18b498c918841d24d9430e199833924c648c420f90aa9fc303ac9594fc98616196c17681b32629356e27c85050af251b2201c5bb1ab50fa6ae896428447088c1f4840298cf12d45e843e987d20242201c0910806163c11195ef290630649df44038446018420187cd01be0242201c0910446100c195806127821e740478045008600ac13b826f01de0a7c3b9874f1a424a0ca1796fa8f9b520c76a829488073f242379289012201840478045202a58b411190b727a64f9c0b187cd08c2) (ReplayFast.packedGroup 6 0x9400988df115a050c47348eb892212bc384894091cf24e40f381e311ce0c2c1878937121e0aac09b903b20a2085c82e48e783ce078c013893705ee0aac09b906e91bf18b44a246af838e4f3c9bf46ad8d5e1ac4356435386a61f243f483bd0d82582246cc6a1097a190246ac30f0121233637395f091831534123935a917702a4a0048b98bf61804b5a48b58a5a147c87648b18cae1562454cfeb23420ecc8dc48a582d63d9a450c52f0b91227600a86350c6e407a44cc52906812226374951a910b01f4796437b80fe0decb074881861e1614126481d8dd64e323facf531eb20dcc7a847bbae0239d41bb91548f53452469547998cb60bba3bbc1cd147d1c46372856b1ff50d6e09b835a8db3175c3024545ad121812288d03720aa0b0482d450d8ba25272283c29d277113fe3e887bd07064bd49f243f583da0a0a1aac7f510010ce617a974a866f0f5c1f0833581c20f32199c35324290ca61c1931c85a7196c34641bd8436085c7af419d838e52ca050c1bd0db9009e32d82ea80470d548a8401d90620e943ed881c802b028400e80151132008c013819d01160284169824902124012169c0a106660cd40848776833b028400a801d011d009e01180271132028400e8015066a067488183f50492023a0cec0270072008c050801d002a0cdc045808f065203bc10a8249089e48443a983a701321eea011c0270142007400a83350116023c0778215033a008c88e803f089e1d4c38b82d309fe405a169c1090141008e01182d3033b0cdc0ce91b48047028400e8015011604240478329048e085401380230a1a3fb47ea8fdf0a5a00fc02c8545280e09dc1358fe285a7028400a801d011e0ca41238215011603bc013850d067200e41d3809901861c4438c871725261ea43a9844f225a43244409597036e550482282d105a6107487d920d22710ca60508015113200740478215011603bc0138333066a0cdc1fa852d007e4a0c3a987170a0e0dcc92b81090eee0ca48ac4507804e0cd444c83f5007e03bc0508333066e490c084877709ff0e9c8ac43f5a23a0dcc89a419d804e22640508023002a0cd419b924322460dcc296803f0456495c94192df0ea61e9c0ce8343082a2214283419d8a1a0ccc19b862909d9051626784cd07e9009e0138415110a0672013c3332222051401384ff246e0afcaa1908889ff0ccc01382c12221009e199911123b6009c91b82cb1111009e19981450db2422488880a10a22009c00e84ff002a0adc1b182c524160c3404746d9804e0ccc19b84430db249f42768998828b028400e8015028a022a234c52d2b99051644e80a10a1a0ccc19b833901de0514888912326ba22840848fd50072026406187190f522204a7c4145913a009c1998015066e0ce40a29227245a11a44528799066e0ce44d89485090e26dc0d886c909d626ca452c339066648b40138015082a106c0a49088828b028400a801d011e085401383390a5a00fc94187530f4e22841a18415082e10940a290a49143028419983370212223244ec0a1004e0ccc00a8337226648c492a852d007e22740778109111a408c04c80c30e321ea41a184150292430a44ec0a1003a0054045419d8a2213fc20a8641033922660138333002a0ce444e8899113a009c00a814b033a260a276d4e309da489c1d6900c913b144427f863b0142007400a808b2a12023a446d04d111a489c1d5900c9133050c2264895a4160ae48ed4891a5ba4752444c333002a476c7269088910b009c00a81449103149428f91370c5244d2283c3370672494c20f909a89db0e944404329a4ae05661d39024814302844bf8333066e056491384ed066a0614283958d246a165c27f85870bce0ca410a80a11f1a444431fc0310a4e564c94144ed8666056419484ed061e482a276c33302b24444276833302b20b1484444ed804e00540a14329866605647c684ed065208b48884329924202860508335066618fc0ac8f8d09da08b4b0940a182b20ccc19b9227066a18fc0c288850bfe59a41d6900d1f1a488c0298339245a1444013832904da584c8bc81db0062149c05092830e9a1bdc08c82b523b5221619a83330c7e061427f85070b163c04442974507c1221627f8507066a0ccc31f81850b165424780463f8c7e22144488159066626344cb94bd0b7648d231fc33302b23e342768023002a03bc07b80cf201905660138023002a18fc4448159110a22e447580cf028602fcb7a4159911218fc0ac893b09da008c1998015066a0cdc4cb8891131a52f414c85bb226e492c7d394e30a5a014c4924891932e0f54475898729462582446c3a30762406a444c63f12fd22061d9901a8c7f18fc19a833309da584c44688810ece22241ba8f55036e4a4c3a681f091130ccc19a9613112a2244444489591020cd48ad833724860cccb09852d111a061427684ff0a0e161cac685e72cd2165c1d2959303e1224619983352c26061428880270d0a493416082b523c922064468333066a061427f8507066e0ce444082452cea162c34285e70bfe59a44488375248647d4abe4891866e0ce47d08f9919963ea2440c333066a584c44083751113483c16282c70572425492695e723c9220619983352c263e0c16282c705723ca47d495e71eed18fe00e850705a2220419a83330a220b4401382b72c2622247bb83371f32)))) (q (q (ReplayFast.packedGroup 6 0x2312046c08d004a004c1b88079028623a405c87bf12bd0dc61b885148ecb02340f3802500261d923d4c0130036022c04681e7004a232c44f87a9131d145600d80130a2921a600d801306121452433c08d03ce009400d801310f622bc045894b0f5301e43b2c1432b851c7600d801305e6145237ec2cb20dd1aae37085bb28f9164632c868c86e30c2443d88a302e221fa140cfcb1fca0b047fa4259a33a437c1609182811b20ec046825905020a6c14b86fd12590a0641d889b05321bf443b42598a26140431d8281011a0964487887b10de21cc43f88a3055b071c8594281811a096441d81d1052e0a04156890f122222ac46b8913216624ca12cc021079e20ec2898501112e0a5c3558928811b144c0468259055b220c1b8408d85020ab404688770042243c48888ab079e24cc49496e91231023600d81e30026258459f808d121e1a143d4895d21bd0ab637e883b0a26079c28081e30c7616444b089210ab6009c156895710f6256c2e780d50dc217d4419872307ce22ba2c8c877107624b4499891f0b22235a37ec5010a261aae355863a86e3078c1b846ab8036004c187851581165e121b8c24f0d0a092a0eec2f903b90d9637485f4855b20ec0f194088503144c12cc5010c75076679b94af1ebd04fe0e484b7256504ce8c78370817b201cae340218042179c46f40b983ce04dc02cd06d20ba0b0481c405782a2054c3d94021827e0964010805712da20ec06a81d111c625944bc85d1095e53048ae87ff10021da43e49319287204cc0ec8913052e534414180b9017a01620ecc1e3110225d4bd488b280b321a441d81d903c60164381875d0eca4d041408297122606dc44089752ea222ca02bc87f004304fc156836504b200840098057110e16d428a871d0e424c6441388050dfa242c47686990dc612ac35546fd82fe530446489a08a2b074441d80d5020203fc28a8867017e528c4d0451583c617fc492405786ca04fc4d288fd10d6271402b80bf13350d9612c813f10760c840f381d903c6145414b88670dfa269443589290ba222044e188c5138a05c41b28955231e26e2433c83b0642079c0ec81e311e2219c46b85d11102242c48388a702e20d9446e918f11e91bf641d8515052e09640f1817f294624cc44089cd0dce03244d04515827e0ab643988972946228a12cc903027e27044e594a312e104fe41d8515113626a44e5813f052e4ea4496830f061225c44e4817112ad04fe4e5889b120621b44b88057017e267a02bc17f0392134441d80d50642076407f87410e361c743b4878f0f924c6414082832a2250e49ea818f04b2015c15684a3096e04fc37e87c12a9d221e06797d08a2b221c28a488b9106093a443c5012aae144c31d87092fa213a437884d30a26140428785fb294e236488d48838036004c045451583ce006c280850900262474aab929d06da01fc74c8515110e583c1b9888312fa264c47484b7017e1002443c50f0c525f4228ac1e7123a006c284836d1d32004c280929d00fe555c28785152fa218a4b078373110626044be899311d218cc7e3451583ce124400d850906da3a640098501253a01fc41d8513004a113425e8413110e4d9406a808b2b860dd44c288e9129622dc266818103921452443c83b110e21cc44588a31126511c1944ccb8a621902034c0691d852e7637493dc970f02fc98849158d3224521f9c0f7006251649a64361ab160d8208ac11507e52cfe28485010b192cd608e814289ff127c2e684fe96131b842dd94a88d171b5c366868a939f10dc9aa49c7897a13ac0d99342880712ac20149bf839a01e49e288fe8877012c090843b02911ece3d981b6937b15340f185310d024b24b5a89bb8b5e145a2a7c54f2ac1005600a8d5a936f0054a4349b5802a4cfa4d9c01528fd26c600a9362935f005469849ad802a459a34ec0150d390e5e00a8396935700547cf49a7802a51b20c4c0150311268e00a948a933b0054b1a4999802a503a0cac01503291de600a87788e1f00543874997802a3bb2321c0150c85263600a9512930f005480f4983802a50124bfc01526e925ee00a902a82b700540ad4977802a4a2a4b7c015251925ae00a9212805300540144517802a145a34bc49f0b9a16ec370869709fe21543524969802a4b242d7936292cf1a8c2df4963851209d20aac15521b925860f1846e9243078c490846e92bb0bd418088ae8d371a6c7dd4329893e0ca24acc6e5166907c601f81f092a70a5cb1e444f807e113a4a8c5d9167d253e09382b6929b134ca3b4949802a09dc41d9384928f0bfca254945860a58324a0c54f16111f4e36f87d2927b072c9bc493b85f2369249cc2f72d6124de0e796b6926b071cb3e493186ee559a493c4b31d8d2496b7b8b9c92470bfca2449218a261404342863a923b00940098142921f079c0f1890e922b05fc948490f8616009a486c7d1242924264418077116d241611290c89203078c5d548f9836a0c9a47bc07b00fa21ba479c699093e0e0c9fa483b907623aeb1581e303ca4bec46fd55723c5236e09b88ad80ee05ca41dc94711b622b40e3883b126e24e447594b6907723cc1858945128e1b7c46f89390d320bcc0f381e3231e24f432588ad2c5e20ec41386a70b6a054cbe888db016e5b12479c1e703c6239e17582e90d964ed20b6c1cd00ee05b246fc8db128e) (q (ReplayFast.packedGroup 6 0x116436e50cb8b66145a499c22d0442432a1fec3fd0989244e4898933125250ac46b5149a6ee543a839d0731b0519de37286769c731b9c36f8e38a25b074c7014af38a5214b45799144a24714c488dc8dd0c7544662268193001544268518984a1fb02a41e6501791ba185c22642cf9e260b3c80b50f38746496286dc2890495435636b86cd0d1910262a58408a1931b4486450cd933a1a22864c5b31d69430e091860aa1670a944c250a98a6a22e432050a391ba4cea84dc30f04a9425e50582f713a54246af1836e82cb005c0b2508591724cea83ed2d327cd3c666a28f191a1541d65808aef02e22c82839cd01162a5d446c3506fade6084a82dc54f10fd41561f28b2e927305fc49c504d9102050c3d4904ca0a32d6c5ac8b0f02e22bea10fc237043e3d52826c01f01d9410630f820aa07b22bc0c15037821604140e1502d9d6a1b72815c2910526018c7e2501f80c60842709c0171c254076566813716cd406e88490f3058640f27fdd48307b93fae7d3923506f249ba7f2c14313093f8e25689369fbf12bcaf04fcd8bb209dc41d86eb133a1b727e3cb670e9230ca7e2c8af04213ef617286dc9f430abc4c24f9f857e0b2c8ba4e13801a384a7accdb51eb236ea142c2850cc2145a7aecb2305ee34427accb232ea234427a9c64d05f2138a4c2d707130a4e7c89c4f51885240a2793d37b1e253c660b88db29e031b8ca8d4efd96462c040b88aee9df327d453489db07ca299a77acf9d27b505ae0b58fa69ddb1a74bc14ee5827a18cc8584ee1824a4d4a76ed7a321413b3e7dc8fc5074a3ef2763c429084e48c2761c54f06d93b06760908d1e5a0dd484b4ec19d820de41b98f269d833c941bb90849d6b198c32f85168bc3062424645dd84ee20ec2f085dd136257da74fc5ad0db93a6682096229d2b45a491a4e858cfa1a0c36e4e7fa26a44441b9911c9cf33d0c89a8379222139d603f95c306f2583a0b2c01f02c9398609e81729cbf5b5cb7f800a9a5708ec6954e5b8de64e324c6c0ab01d924c64b5898d016900be01789309cb33d748be837922f1392681297ad2019390e0198d2a82d705ac85742e7916e0b9c47b85169c2700644d1479d848e1e726d2d03721aa436a6adc165038534c608f860a8f3b017c3ce4d2b8a3e517267fc8af042533d6ad2868f0a6a26724e1c11f005105564e1815493c3278409e814113a127864f0813713f52c6e16282c921e10e8634e83a094835754b38858e947f1a7424349cd858a0b2489c49cb8316070a4e4d1c10d4647124e2d1c721d20b048c349c3859644624b3d2f112cd26f632c973a9377165ca3349b9865a0cc48d649a99362220a4d3c5972cc9269624283a18b5a0e82241c4830141268634e848c932743a44c7d065057e461a4c2d70713030b2c4bcc2bf23f925c615f82c523a925b621c908292d31bac2c2938c92cb0e4c34f8fcd0799258625e93430d9613aa4afc45908ea11dc4aec6dd00d22e5a44bc4b5112d187e0338063038504ae095861f2b4d256e294939492af110c93e4955808622024a5c0af038524962b683070ce9247e34c9306923b43c48e882351edd24461ce839b0b5a122a487c2892fd5242e7e487c5116e26ea31ccb1b1e85183e31c890b0c1e18442fe86030db9242ea0b8638872310fc9dd437187220dc2034c39100d124261c889bc8a9f0e442a748b9872222e2483c39112d10a961c882a492070e44b8648f787225c4a3acc3910eb1182e1c8860a91eb0e44b4048f187223c62476c39128a923a61c88e4891c70e4494d48df87225efa30bc3910c2d23761c896b491b30e44ab841838722060a465c39126d11f161c887c491930e449ac48c58722433245bc391286d04961c8812480b70e4402d48b387224e22457c39126ad229e1c8932c91470e44964489f87224aaa36ec3910db9070e1c881c291370bcc75a942119e9225e36f972e912705fc34c92c2911704e451f48878722185cafc4883933a1a32440c391257121fe1c8806906d9125ea70849690f7042404848778a0a13f42c548738e9e4a9cac7486f801e0e6a436c6091dc121ae3d4881e90d30ecc469481f848a56521c8c3911c263bd23d4c00d28f51b6e116863e8d9f010c0a1450f8a9a162a26cc36b0ab113562b5856f16e9134e0a9951a826b073c182813487230e4426984d5092e379c6ed84a317a1125e2498bd7092e2f3a249c499095e3782206c40d09522902206cbcf09262f2a1c8c40d0722136426a850f07323b721c8c4d909aa143c1cc83a907460e442ff881f274e3b3a1c8c3a307561b6c36786051df2134c26c88691cb20f6473f8e9f0212390c077839104e23a521c8c03107221d1c3a687a91d0921a626984d92b8a0f62433cc810c5a31fa3d4d29309ad143e3d485030a16143c3bc47a98d9e1ea440f886710d23b941d18ece90d30ebc1d48ec090cf13ec287850b274e269a40fc81f1cc20eac772481f876a0ea472d47a989aa13649908efd076a397a3b2c6570caa1b5c3bc953086930d241a3800d103d1c7623c90908a2b08cc1189690871b587c165838c86e31bcc30b40b9a2624d92046c24d0121006e00d94710eca023447b8908811b21dc48c80791155006e46f81e3003616144454021876a46a200dc86910ce1c7401088df0036078c009808b049e156c3d4864d0eca02344379789079e) (ReplayFast.packedGroup 6 0x2e7c0b88bae86af0abc20382b0802b0d5c4ae8015019a161437981d3126133964408984802b25741ab82490bfe00541ea85850b0209149c085fd07a6180c8918275256a572c9ae92ff054a036c1358fe5280613146728d5b20e6044a6adcde71a2e2cb492d8bd092bb0d5c1ea801512ba09b413993d902120f4c127832b061e45349fe495d86ae0f5400a8f192b96356c8659521278e1bcc0e9930127fa25748a6c4d9013e2fc2865cd5b1e320f4c1ab83d5002a171c2fd8601049e0cac85184d9054a19e2839c34b13093c661ab82432702021c04283d5002a356c37981d307a6136478c93c727fa041c761809f2c063e5c57695390a72261278cc1d30de6041c2fd8955054a4422672cde51db233926adc30f06ad24a636f862d0ce1136678c8db486af356c1ab84d907aa005413693d9269e41cc6648928a0e713641ab826d27b24d3c6ad8311002a17f406683d5020a042c44093a70afe1a142bc86eb114e1a7426284512682064c6358e1917d2372c25b914c9ab704241ab49218d3a188226cc35706221bac1ea801505e613640849521271a181434485d30baa3814490952913622eac04984c918be2b4c5b88d5b2d4231aa26cc27306af0c4426c835720e617f4453930126b941ce188931d09b30c443758357271a18140e993592c5a4c4a1abc5ff062209bc9ec83d5002a0d5cae595ff0bf60f4c26c81e3175624a21abc6eb0b8e09bc9ec85c501de54dc1e985fb2a723eb4b1690cd073a22e43bc88b1044611bc7f6835711c1248649089289fcb142c2d791ad0db925beaae824e83eb25bc2304131a4d244cc92387471f4500569b18015026204240fa86f303a60334498c1050bfa220440cd1232165199e4bf90ca83eb09b49ec82730bce03bc1e9824f06564ff404f90e91ece2fc48d78819238504c600a813104920f4c2ff8275256a180c2fe95cb048a4e042bd858509b64bfc9ae80db0dba09ac28586672806131424b9255204649ac89991c107e63e8a098c1f502621dc60e9930126b24ff20fac1312b964d8c2fd86010b8e09bc9ec8015049e55742da84db03a6428c81e82a50d2a26141a581851eb24da48394131802a090c9c0808726c6136c09883d3278e09d4083810d256a4ff4440809f1f2e07d4bf297eb02ca500c262849720ce462415f90ea88ef11dc3b88450826300540439363026200940f3851326763f92098c26f002a3ccc121808726c6136c2f386f303a6041c2fd8881214624c4264891924d2408c89991c122f604c2498c477010e1144226916107fe24c29b4c4ab15694d8e1878014a6c32e9c5e3817117254cfe5e28dbb29463522996cd891a7a528c5db528d97aa37b4a518d54a4a302bc135514d92663da48a6821b21d5246626d94d7267d005618883d3002a004c280802503ce4fc494e81431156235e34289849157009400981431f5a078c5d589191156235c09b8ec0921b132423a844c802b243400a961b2601005648692510afe1bac99680150bfa229c34e928d0d0a125c2fe82a503a64d7408280cd110249b48fb82c321554d7613a92ff01b650c2928c6eb265a4e343028e050ba6548400a890d09b60bcc5d5925124a54d66aff935783ea09d2928c4db0d124ae44d884c924a23e8c918837924d14d4e1d283ad24624e9c8115341824a1d62996c90d265a4f6406f827125fd4cfe99a84a709522f5a996c5fb0bfe24341e982732b9657fc26cd2ff03a6037482085c50b8e267437586dd0d122374ace87790d424d0c26c490d921a042498ed62d0bfa17fc46093812182229a486d62d02121bac4868605271a4c4ebf58274921b04241e9826f27b2243287ad3b121ea073c5594ab58dc64e6cb94490d8bf61bac2e285c7133a1b7434a95371e6658b42af85b5202a1b3c344862311ba56743bc86a10ab20d44ad9822307ee1124248890d08de46d47f691a3074e3192486c6e306aa1a9c87a81cf10aa2ad44868aaa86ab1b8c1aa93aaa623043408381c2850b0a1436e53078dd600520aac12f02a93e5e7cb82aea5fb02c41cd52f58c3e083a7abd2dd232d24ce4998f57042e3d12664c76719914bc611d822f1e854b7e23a84bea5bb3e0c116910286a7054c0ba83530e4d0e861d087c4843308c410c8f54a58722bc1064ef19de24b0a964d18f226253b2961d1312a1e0da295cc9b1210502e605c918e816b06e405a815aa49b12ac92652b3881e064a955c15b0052070c09382f0a53705940e1528d87aa1312945c4af1775494e5b28acb18aa5d8c6274d5b959631546108c4f18920544aef447788a2113423b84c4893b016c6ad4495881a376c6e5849d17a1103624a840ca4a349445b384a516d5494625497b898f331e42508b709137226c405524d896e2dc20f7cc4503de32b2921c6610ab1347e2ec8d1ea44743848d582c12309484e44f8125089920662908031046a2062906c96f02b646b20f7c1ef1a0147d628b8eb5116e5dc28f1c53925393ba637586891dd21b4446c415782ae463a8eacad9060a321a8dcc20d2b82082a8d6c5490ccd33967188e011ae25c546724af982e22be28d0cb33160605c4578519d807a40e28c1c1cd140145f618382ff141545e675a82eca2eb0544aa594f0a2db06fc2e18294a2d327b403c8b64a2cf287c03c8c529df33be4531515d91d226128adceb505e14566a418c94a2ab))) (q (ReplayFast.packedGroup 6 0xe7a7f4c2f515f930b618082f71859272e19189ca96372c6c8cb40219fde3fa401091a49fdf3fbc1d783b11fe53fbe8e583b31fdd4dc612d844d0a160e4c20948a9a6e222a29f2d117279d4f764f0829d1cbd2b165628ad4a7b318543204b19963204dc5dd53d38dae1b34b10970aa79f09d42d893f29d3f4ee468f45a98b523a7a9e2c47f08914ee62d2923882e704dc0b953b7965e41b66f18deb2ec62f4a58dcb1b20720b1c83650e38596438a9c4d38921d923c645f9238916723c4b0b88b2a76b1f147e2539f8dde23dcb8c4863823e218a7e3c6ef0cb63f1a2d0c5a111414e6e2d785ab1d094e56180800aa71341a416591d0a70f196c47b46638d06198a02cc15500b13ee601f8fb8a70b08bc73f5383895a2f1a9c0d35f11414dee1df95632b714de67e590e1074e43929b8d371287e3fca9b8c3a526e11a7ebe0839d07361a7c7424af58dca2bd29bad7c1281a1b729b8c3ad1fd14dbe8d18fed076647129b6c58f2baa02429b1cc551862313c48f8b64a6bf140c27d858a9c2f58b470b8998a6bb1b74a969430895348cc856842924e1129e25484a7178d3ee601b803b1f714ace20b9264a55b471c8d18423238149269569248a48f49a49188373248d135626a8c090ae22dca60dd2b318354d5ea8f9736981f0a6c6074aa5954a0a6414e8a36954b2a9414b8ceaa65b2dd463f8c870e923102959d2b305320a7451a52b399d20a5c5514c1b9836320a955cc75190a31f4b7e8ad4a5430a5c14e8cc2a4e731146c3856d1b0947b699c88ae8b6f142c2db51bb80224d7a8cac451089a12f420951798ada29d28a4c6f327fa4e34bf55125882a4aca0acd25702b248ca887d06921da0afc8c5497f85ba22dc4bf510d8faa567a7fad1ab23760e9c7fa509fa24e47b415f909e9faf20c4950954e9fa7148411796869fa33f4c7eb911307563f427ebc3a3074e3f5a7e9cfd3221a0ec489246638cfa23dc4d8465f8cbe198c3bc9520a1eb00540485073a32a3f9c1d391909f8f0c2c87b488b838e222a44ec8eb11391b1e31986c69cc30c147304e398b462282249c4ad09252c2624f8b08936f54cc4db4df3896e37ca4c3c8eb130d25ee475897a8c3b187415849658dca38e22edc5db12c93e0601f94f69ca711cc21984fb073e007c27e84109b43155436e4a3d838e28f25f3c6e717cd347e2d2825a960f0c7c5834ce5806e5a1a5d7c0152c650076292801c97370c04b2648cb8dbe5b1a2d0c5a111951d5e114875692ff171c00a801b0ef225fc2ac4b3f92322ebc5f44207a5a6081ca2d49a3a46248dc21390889227417c87082bf2309199e00a801b0ccd22ae00b826b1155022602090470111240616591c69157411c13a47cfa3564384165905e87ab3f1c62f401587aa005233ccc630c5a31921e9cc21221e314a175cd891b0e2edc58a97a71b01067662a8c3116ca2b2cb20819c802b394c1758273002901b62fe860301410056175826d27b219e406580cd00da49cc00a86f303a60c9c1e982f30f9e4ff4082960301723bc4480815b0a024b1c455490181723bc405b903702f22404a918da11b062f0458e90f52bf5240605c8ef1016e548c55a8901095a12ac5e3490197362f1cb918bc48f9f074c00a82eb019603340369273167e056c8a48531020a339235cc2ed2ec2056a33cc10905d71ae42e2801505d657fc03685c70c0217ec2da83d3134649cc98092ff21460374b7186791202244a33cc2e905e63ad417886dd0656083c99c87cf0cf22ad69968d828f9f19e434a8ab51a8a36cc5e08db5163a43d409b817f038e1b7c3e74ab5a0e61a544468491121a2ad40978dbb178e2c8c373965c8ee35be47d242e9a2f2078c17446b985d6268c3b8448d891e123421984c885d701b4939801505d617142e386010bf63eb475a9627011e010c88442eb802a01b41e9927300de268ca9082752c4e4ad4a6f84ed1a3e0bc423782eb029e1ae462f8acd05e6508a68fcd1f27f9268e4d185ff24e609d407192ab1f0145268a4858c9f033e0497f52aba602268e93985ff134658b407193f2934749cc9c093770a6217f4b1690151346010c0368984a1eb2f0425b8db49ca7306400a406d802a30641e9806c91b308ac7b3406dace201b400a8e530196079c066815b24e640dc1bf966e80db394c87a8109002a0b7417080cb03ce0334082810b255601b49e3938124e61bcc9db88d89ca759c487a801505c20b7416f93810de64d5c2fe86dd1ca64c449ae5357a1ea005416e93810de6074c16f93570c0943d61399671002a30642ff80150b8e079c2e28eb524e60b7497586f305e616d415493632b9617ec5d592ff0dba22dcb7186950d421224248936d26de2ad487a536f990e2b645bb86e72f6d4db65b88c8115a65f6c61e5363a4e640542fd88e8a4e700541849670825304a493949cf891e273c4d04999aec226629a9d25526a649aa9b0c3ad24a94d6624784331341005600a9670a63b185c2305245a48a465a989c5392a7146868d08b3095f32d545868af916ad46b63b295a4a2f72ebc60384b117d145360f593769f8f3f1c63247ab87d6510c3d550cb8dd61a3263cc49718f13e1e2e28cf49f03036c1354f4f9f020ecc7c34d739e9e35ca78cd5210d21356e6c38d3d1b1205c46804baf896612dc70c495d9852320463f8171187924c69b08bc4880f) (q (ReplayFast.packedGroup 6 0x407200ec6eb002a006c2f388dd032a19ec7ab85a922ee5b5400e921087a7179c07183d31dba1bcca5381b506b24ddc2a685190a6608c4616854917fa584c2aa8277272e5a1c136875a8aab0054455820e8a934f9c2ce855486b30dfc9d18359043e15242c68533185a45ac47395e525d6449488c844d18df0c1463743d3a29a08648cb81eb1f06486c8a891030b1a00c40288527250614f42a5874d280e483c94982772daa06dc16883d30c064b1c4649005265650c21e9d20f1f06482c1ba83d2a6570fcc059921086b343dc10f8c2c844b0d648e2421f843e0892955c26721293ece2998fb292cf149c4b39282a553482c4699102a48314dc1a5418b8032062a91dc4bd26713f6e29b8fdaa3c314e47ed8708a3bb110c7f951cb8b5e1a8288ecc5527c63132889c127056d3d5e0f288d89eab00541ec46678da2195433349078dd615e44da868d11b3241c7f948a583d20862112d1971ece08948a54237a32e229483242319eae23647ab8237046103a607493ee967b18e4a7591328433086459e4d299d6a0bba113c2271a523d52113c227044a3e92861d0c315950bee17d83071a1d44467c1921924160de4ba08f8322a24864802920b04525a5287ac3a524a943267a183772239430e61082ff18a542be226845108b21cca84ac54d25510bf657782fd1641402600b8019201201a20c5c0170316187a819cb1f0ada2c8280ac5ab0b5e228a803c89f24f930b66168ad705f22b1a616c3051859241615c82c723f908c67b3823121d1086610c89049fff4fbc00c95f49fe71a0446e8cca9fd314e47edc43f068d3ee62aa93e69f0b3ee417a830115dd3b7676e830106062c822aad2cf2512117422f85551f09236646c8f429dbb3b746294fb995960bdc6104c2785ee01e46178c29184e1b8c0a98e989f5b0af486e4905920a3d0a7d0c12705693e7e15b82b31a45369618083031fd114462888f9f1b49221e34188dd110d3b3e7e182bf1ff93a7e89b90af057e47ea742c8f7114138660a88d249c2f5854888494fa4820b048f04927a0663ffc7ed48c19182444a46bc92717d1230691d82c123b922c60a0813d1565221e3508e8490f71ba43708e188ab31b5c864455189f24e4202ec87b00b9103e5bf829917a50b7e0938028844717542ac405d80ba50149d2805d80ba024408694df00b654e427e85392cde261202ed0f50122405402e858f26da306415788d680bb024416f962d07a2017407793c5044643d420793a90c7a30649cf869f239622fc690846f27e609dc14f87730e9e154473f8fb92505154662296411d9d103e16f8091202a58b402e93c5044643d47d083d126ca4ea438486f5130a0b8489282dd056a23a49ba846f09fa4afc2768c5885bf024416f888727f6103c44382df0cd2017404893c5044643d403795d50dde0bcc2a888b11a42425423788c104ea397cab684ed200d23060778277053e1dcc3a78e5f2cc650ba458d0f5273d15460f6935b0aa200d49ad84f90c81221e87a840f110e21dc80a93f0910f103c16f80912bee1bbc3448655130a430c4a79310881f500416fc05d0c7a0b7c18890f5278a01742c7943685bf017431e805d278a43d42c7943721ea01742c793c504464d944c282dd081e4494237911918de31ac63495010269096eadb8acc80bb024416f805d27f62304458405d9182096c16f80910dda4f4425e90152c5a043408393c50446221c21a936b00ba272c9d448878dda1134afb95e3110d23060488c1905bd096e16f809104b65752387c70f15a522c622682b313091e0e80083e9058a3b3a387d4231551096e16f86ef0122306408393c5044643d47d6962d202a0f5c387935f11821a1412d9483079a17e49f9470f8f06385c31b863511621c3c1e64e17abee4dc41e647838cb24dacaf18ff307f218dc387449da73626c216fc2df2752024416f93c5082a43d42c792ab0f06405408681071c2e1274b2497bd130a2094af94e17a1ea163c16f93c5255602449d086cd0d964054b16810701de088c70b802b1d3d3b761828aca9d3f4d5c1eb83cd26e23a7c3118d21279e4d8c13b968b1cfd1e0e11187831db94aae9e282232c5a0b7c87a8091020e4e8436586cd29ba0f5c1e695a326564f3a87ccc63053237a21cdcd85188a0a6465642df86224f1411190f50b1e024403790f92c5a405495583d10dea4f4425e8825073613b459b95cf05be1854b379310a557188c188936505e62094ae995f32b9e50fc9c292aaa87f368c58f8db1026a36da87cc44d25d6261284ad0891f7e425485690f9208950de9ab9501243a273485854239592528c56c4edda432440ca0b920a9d9f3b3c76e83ad0766421a895cc2318ca2d9c3638c32a1f3387c1179576a087410c89582c321f1505e1179414a81f4a346f2540991ee48e20a4c89f02914f1604893c5280b04340838954a7e30adc4c253c5a7e23d6c80a93c4a8074df42858b40a73f19f49cf448389064d029f8d3f128033064048500798be2b348038c22a1c7418487191b2a7f71a14aea53f58c2a264a9f8cf5b262643d42c78f5b104a470c9b78b36a4e75acc093c1270246070a59bd273166e31842b58c62a39759fc9ad44c1898a1302458c6370c6a19f434f85a90e1e26c474288b1239654da9e2d6b31325472e7f0932b281a4f127f9d5bb29ba06fc1e68fef8b52) (ReplayFast.packedGroup 6 0x501e09b884ea78b525c7af4a4394864f1454f5401a94a2282742c6870cfe3a129f5c10529b12bd6b49956c833b4fac0eb8273033a4c04ae59587279e47b45d58c5118aa2d946188c4502fe12dcb6988550e7a530c565419da7d609bc1799401033a0c2ca03942f17560b7417287090dea23dc2da84bd2472561c2db86a11d121b7457a85e3192950be5078c5118aa2d946298acb2c820724370862d2b065de462594611899501ea17863d012618765d582dd1d1106769f5826f280218740ce8bab03ae501a0cecc3118420aacb30819c8c3b53340eb86f5285e50fc5d582b10c321872a1fc0930cc63a22a1bc9db14d2292451c950513e950be5078c5118aa2d946188c490dc2072448a41338f525794099469796e62dd45bb8b6916ce2dbc3168696a2a7454c5ba428daae60a941468f96a8030c2412781d72802501e38484bd2b0e0f6c9e0818b042550061849745012618f42db93fb856226129f5c273225a0f828afcc5522be313a9e8cb7716c64934b6953cf8612060c12748b3aa0a30c228ccf591262136428c83e5267d1876bde861d116655ca744ce8900b14f165028aa72946295236cc1b90db14e9656197511749290e9b68a432ea227c41f28a46880303dc200494992920a3a9cfca0d142a2884a488a1aa6c70a749b1539b83961392795cf2b20cd4e4662a8c53189e5b6c5b25385a3362d8a57ac7a915ea083c5d5537192f644c24b7c30912dd303e6078c2a94872a84521817114a14db64eb89e913b205c44f5536397160a5c5b9535b853a0a5c671535796ea02fc50f4daf8c2e36ba9aad1af238647c47b34f3d847608bc79e4fc1a1560b2c9364f2b9e5603dc7e051ed83aa043c06e91eca6a71bb48665335a99a198a995c1d51c514c76a41952d07b54bee9e083f11fc14b8e019803d1e354ace127830d2ab94aae87091a7046a3d8a79fc5b72b0e14d479f92bf0799490e8d1941521d148fe16e95728cc716dcac3866311e1126e349811baf92046c08e9036892b4f9c967955c881b103424d8494a45b014caaf497ba7820cac4bd93eb051d4896109830d041d47b6ac3820e86d30da4778836b0a0a01947d0514d9cea463c8a646638cc64cea8cdcb6f16be5c545b45155a262082c7028063079945363d4836ea24b12bc553496592ca1b8c3748e3ca2330d9c92146db8daa1b6a7c3cf8708c14316297938e95eb2bd4622438f8c360e3a57aca0f18a22d946298af5182536be6d7847522aa4312888c541280d43f6a95852b0a4248fa868d1ed041d0f2615782a50562049c1e4977aa18b185c9aa50afa9de3212259d0af096a12cc63250af96ee12c45b34f51a18a235e46b84231ea1235e9599236892b103446b8494a12f1b2c7c3449b892a126c2598bfa967f2cfc99a4f4b9e96450c11490d081fb02fc07e500d85625dec15250018cfa50227c3c6d10dae0a127a8c419245937262a785168df72a7c05f8c048b7b1bec2de4d67979637446e4951d1b9504ee09d8d67244a0ddc91f46d98d3a123a1ecc6d907b13a7e05f8e4898cf24646338de69b4b0e4c75a4d73803254f2695d19b2322437c4348fe681cb01a40e1887f01ca00a24a5c0ab1295047e08f88e8985b0da41b585032679202e9719004803b4ea400e422786f234aa00ec227003a005400d8f87044e202a613cc2905ee2b4a36dc3c30385199e32b86668cbf1bac47442278bfe00742c2822686b3165c36d401d803a0d6412980150036529c0d985550cbe0bba1acc01d0de6092c1ac4b3d814643f24d5cf2908523ea2483cf511f7d116e7c680f72019007600e845b003a094c6b99252803b17fc00e48d9943627b4510942b14190076405824b003922aebda93fc9017094c11346fb8df60cfa3cccc5f18ca2d9ca158c32816b06fc05a425bab6e096c1818b308eaf07244f2463f83a2072c4e845559b4a30b228ccab11eb21306a518b00844f4ea400e95212b4a089c72d9131030a3b74405925288b748647c183792415089e00e95212b4a1304113845a898300742f39197243244447c1921b22a2482c28d83790eae09b4b6a445b985a0bbc0d994a68813113422d90ae87a7237c067401da752007210fc4090a2e26ac98e401d802a006c1e993070a3200741e986eb002a087c26085550382435434687c50cb23e143879097139a309a2aac57f002a006c98386eb0aaa17642e989a9069e49fc2cec00f27e515562bf801500364c1c46c92c704e9130600e821f07a61bac26081c121aa1a343e286550562005400d89b50afe4c1c2a485550cce09d445d89848aab16c413684ec898317f41e9867b0afe005400d93070dd623647f992fb135213040138799024657d22a4cc3316ce3194a518c5e8983007410f94a703660f4c33d801500361bac46e82b10afe4c1c7f989a90b52164c451869d11b2179c13a85492b321a4c2604549882a4454a818693086a2cf42a48c7926a51526bea85491f1a18fc91a4549a8823a7a00ec3d3002a006c983801d0a3317f428c86eb002a006c0e0868d0f8a26d4955820c8a3317f400a801b0dd619ec48488dd212a06547ff93c107b100761e9857f002a006c8cb8f832436007488185fd258e401413a83f3120e16c4908401da2a2465c110921b002a006c98386eb241617f400e868d0cb2494c1ba920f06de0da400680170f520efc83f80cf2002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x674a02543f82a2071c37296c2a80b50148e595cb2bfe074c0e180db26020054a5293f2a3975014a1f9405049e572c19281d306124bfc98091caa8b31b741728cfea80b126c9fd41f3ab7e09e40f953fbaa12501400a930506124feaa2ac6c12c21512e1d49226a88f52c494e54438a6e0672a20c6bb2e9d5016a028273287f093c9808309002a09cca1f80dd25fd50feac38212a80b0c240e9824f280a572c980810f0c3e381c1928cfea80b074c082830923b62612994c6d3255709b49ed5207ac1e17ac1c651cb9c0e40f289ec8b723961b72786cf0d00123df26d2c5a92dc515666d28558a1831aec33850bf8a76433285ec52727c248227a5c4ed28093c5eae1960f046a08a485f8f4a8a9f153c1b74f1187d208b46ae4e0781b643026aecf171e210e7e79e92aa81630fc487540a1879a02c41cf80a0815f02bca1880a089ab13545b28bc50ada2f0a636d13d0bd6381a284c56b0ce9140628485010b1525ee6368d5d12f50e361c69207228a0afc85e4af395e64ca2a1bd7c52e15501660a8c4518ae308c3298c5aa5fb02c41ce439f890a0e7a6b3cfdd1acd4bc607392fa9b23364436e527797fa54f4ac84f45972e0612460d13b11820de47a25273875e11a2879c3af21e5498662791b11b65480e68c81711aa511ee23d92fca403067413a4e03837649ca5a4c0151c051dc65a492f10ee1449e1169126a3f33df47a482c11f6147966ce91e523f244d28f2d0c905823ddc1bb91e4a3df49e41609202a253498489482c123dd3ebeb608faea3ff49c48fcc2c123f144ee89d9277058247fa8fbd1f724da0b0489951cdab964c04820512d802a44b28d8c5710ada36c288ecc4718a22d9488e8c44a27b44f485a82bf240144968928a9ea31346c4b688ad28eaf071c3ab4c11987e304414d8a0ca13b0c241574f91abda0c42272c6e309c93e3e6a6863f17a13cf679e8f8e9f170ebc1d2909c9e233e447c583ad1e2122d645a90e10a42469a1fdc01f07f607d28c2c1fb2905455678f91551edd1a9635d86a4a03f24442444dc991ee3722148d397203e0a420afc6d7231e0bc40af95e8a16746248e64fab857246127bcc5fb0c0242ca7a2cf451f560b047bc5401a05203dc7d48f7705823d0a814d0291ff20b047ea461ba12e186c1424921924204c26fbc4cb099e13446fb53f7896e213a9c9d4ad27ee37b29aac4af095a29da926c6852725381650089f70956281a07dc1cd01f51a9636f86a487fb49341fe8b76893f4d5487444938926125c5e88c07093e2fea22dc45b234536861068e0526723682490c92123814a6e135925101564a6a9fbd4ad181a12b471d49219f4603dc81143fd895a3202173c4c507fa2482101c20305cd4f3e117823b1e352636143898ca6b31b943708c0ca677536c55e4e33a42e40141d8920a8feb411c3fa4493892638ca88cc0150b91177e2ef9118871f168c1c7496589b6259299ac4430c794c1e2849306934b02c44d249c383ce270a4e0c01b002a27024cfc01b002a267a4c5c01b002a262a496c01b002a24b24e7c69d139d242e377890a86c307249fb432d865a0d8234dc69b2a794bce34e93589fcb16ac7f242e783ce0b9a307c5310c1d081e103916a844f00cc113446b8c9a11aa943c06b0495462683382c32311498e9439510915b0c1c456463f839e18fa917c4b3167d47b6256922e9b5f1b2cb8f4437886e36ba8edc127055d472607b9064a3635b4431f4e33af8638ca8d2cf1f22ab0b2c79b514d85124fba889d065238e109c8e050eba5123f848aa4f699e3e41a41bb9060884342ac936842124c50dee1bd91c89b3b4bcc7d4464383fa190a4d7c2c123150dee7b490eb23e246c20cec19d06f61026124805c86f70dec02e819c8793569c28295ac86f74cd40ce837b020e04340438d9d06120c9444083c913090dee20489af15da26bc0ce911321220c2446a8d9d0812027c192860b06f526be1f0819d11aa01bc4d75113a1fa06726cec19d048609bc6ce8290a1fb1ea4a505091802259e26acd0fd1ab13676aee96188c37186c22e4945826e251469f494986462202476d0eb08d24692132c2651291102699a8d9d033a0184ac3836d07a20dbc083810d11da1024a02819c91db06742db805d11da0c248898984a11b10242644d9d833a23546ce5075a11a0afc8ef4d9d833a018404580430022017412195870b6e0dbc99d93f1056a463a4d7c2f306121c2449884911ab650dc3379075164525ee6cd856d1b391fd600d9599135d0786121805c833b23140f095910339078646281e08f77476c1ba91e483c325ec13981d32bfe572c461930104de03bc0ce9091225a47b4a6695870cc62eac43f813b03c24484295875b25061d443ba829f04f21eec3fa5091a602572c0e99587279d3a16450955c92f725ec742940112f539d6122850e92f706740c2897b229a0674191832506160f2400d95870cc639d43d490909eeb0dcc7ba4aa5954a3074642829b144145360ce818512f60f84a1f913122993bc68c78ef0a29b1c240ce83db078e16dcac383e1003613a43318fa1229a0c42a1fc96f12f709bc4bd48a1a7822282073d49f01ce03ac1b5497ba7820f6a450c97b065613e4b2a419d91420672a17cf9305823dca8a7d0f1229e086c7b74fc19f8244ca450c52f11424afc2d188a7294938ce6f384a11c65) (ReplayFast.packedGroup 6 0x1f2c37287769f530efcabf4f9d8b4a11cc9be827f003e10443ac84fd0c02551a2a2c6f10a893e2e7c584b709562f027c5d3831b693d561b3936a8bbf177c1424eeda3a246cc87885bd1edd197632e8eec92ef4e5c432897704253d2e37184d29c87596c70a4c0f981e282a113c033044d381e1e683d69ba73a140c24d6981524dea6b3d56f04d531e6bc78b4780be19e25a0d065084a4702595cfcf1e1e08b47f34a199f120b047b84817a80a0952382c8b71f410b7e2cc88170e09079e0f380b305bd285e09b970e896312c4b694a0982ca252a3bcc77927f90b4e377830b05a5273e2c78fa4938b185c3bc49bf888e0d2c22549b3a12e11724bbc57b04a9256e329854d0431240e214895a919b08b4933404f81de260c02792669113163c9bb801c90bb15040f8874f254e1d34949852d042e0de4595952710b921ce14d85bc90db44c413888a090d709b41494823848e01722dec521046a203c1bb887289e7148411a837700a6020a113c3790bd6146c11384f30b791fce90494670e9e13ccac247ef9f521fb691b837924e11f9e30f81e88fc743d493547d1aebe58923e5c0510436020a3d1c07914211cfe8478f8b21160ea4843469b899e13346e946978032240a343c7a3068519e6126805c8ce700dcaaa95648ccb00dc0188f0a8ca70854318c05d1135170609988808b13126c7ad4331866221b2286d483104506f686e81bd228d13767f493bb1c1d129627586f107b50f5e7aa83d6892f110c384446b80ee10aa189c3132665118e02e8f6688af03542e7829b137d113e3f6833284d3054c6b4413b861651e2098c0911ecd036e099814300ba074c231810f01b60384ae5845704d204bc17981210262407c26d8015089e125c387965d0d2d04c6179812f0262115c26d830b0275118e09981d3020a220222bc2690e1204bc569845718fe2dc464081c7061630a4a7f94b51879115e09982f30cd20c4400a8c7d0dca19a4569812f03a6050c4408e4d16e2048406f92c9038e31cc4339582889f113c37496ce889f31f43728c7e84d304cc0e9888101c2024c098801504d212f488e4269a2be04c600a8131033a04cc192849b03a6220475887a900ba038406f80151c0e4fcc761935f030904c602e80930266074c220870911022d240a1802501c21ea422080ef274e0d2c2a4897709f231e41b68130827700545658c511842313c0a888888267074c09986ef0086115c023830b239a113cae595ff11864c04025800f04ea4fcc134956d0cfe19645d58f4a8267115c2278043008e572c0e995ff1186043c980804b0026003c00a827527e6381cabc8311064a55b4bf5850309f6142c2c48d910dba04cc5d58665139e447409d84ed0cf1115e2278043008e4c040079509239655e49f9444f809600540ce442faa1218f48e5442d9e660672215c30129cd0f8ea84805c84d316ac134935c86530174a84805d048e005419483d729060434083810925da5294042808704920f8c13a92512ada10ac2a585870a620c9c34d88810d9211342478193099203646b3442b9f3a0cd21f1c015294a14bc88c432980ba09249d440d9a4f6113cb8e9234805f0054017842b143d00be9fe80150652286c4e996250ffe1f24b6883e3142a115ca9085cb0bae17645098a09242a0c8406c943906a21b9c50b846326ca53740a78a0b005e11ac50c43e3802a0ca450d86e708ae285c2f389d32c46200c39587e3107a137431897511cc204f433a86731416192496783e3085a10bc25283791c85137600a964a805f1b9c26e8803107a282c8be9229119a00bcb72442b802a0ca422b8a1700361bac98386050ba626cc9cf4329802a115c50b801b0de218145078a110baa174c1948a1f1366383c50a92b9067a274c09e974286531bc430285d5002a54849e3894d141228441e78a1308ae285c510832908562862194d43b0f961fcc19489ec885728444e38a1513da12c4507833d0c561704286842a8b8312c43f3873f13a6071c09c937f141914361f1973a88af143422b93fc8a1b005437586050bae284c9c68a09141e14343298a0a8a1b0c2c2864457802a288450f864b08ae210c28682f32c5d115e00a8a1f0bae284c2e587ef0fa2115c507450d802a4ea44e996d1002a286c2ec8a090bae284c51086e30a1a283a227c3b1075e409a21bc54b168d0ee687491a3007e10dca3f804303c20174237844f07721d4c576871700c2022c077810d020e0424470889f1fda0794af5896a886f10248d190e910d6113c23483b90ea210545fe86f90a9659148e392ad083a46f44e285c10d0e10dc9668b968b831054b2291c7083a46f4090958d238a4c145a091b50c6617024e2c6030bfa10da435ccc9290a21ac4e254858a621a14b3a547f8ee256441dc547dad2e3d9a5a2c125168951ee25e83f7138e13ac36896bea8ef1b7417082a4810700c404154758c2e0a142095471988a30c45b28a0f1be6315281ecfe1079a06ec0da81bf2b3640f28c5d18b1ebe08d486e45df8bbe1a7291dcab1096e2c8a7f8d23b04250e3e228838f08993f2e7e58f0b046a3fc20c8c1c9017e0642a36d289208206e4add4d079a0e46a26c8c2e51b213ef6a4185e31f79517e6ae823507d13bc68988ef0a8bb46ac7b7837923a1516e81491f70762385aa02d50923954fee1fb8492a3974fec00a91cb2ab6)) (q (ReplayFast.packedGroup 6 0xa6c14c8a1113ee292c53b839b061e0c2453a817114750e6e9d494a314e10bb61768bd7073654241768bd316fe2acc5ea85cf0c5a0c14207806f176e15ac33a88430f362ea40b8969d172a2f3418494650c5d103e559950917aa0c143168ba902e22e5418496f32752156c3e88bd08737103c176c2ed1fba0e6c315885f201e317c1f284af18c6306461195051865403e180829920d9217e66083e5095e331460c8c8d2a0a3272315d35d198d0e6e176900f05e618ac1cd83d10dea3f7487c8cc7198630542b79351198a30644388da110be11ba87cc2ed1fba04dc80782f30c560e6c1e886f5038e4d7487c8c1910e23684384849110be11bc61994b51845217e33f943710bd43e659b935121f14d766f5829918c94d4609b86df2f4e18b40bb807d2613591c62e42edaa120bb4984900f26170c248d0530996665424598862d165a2ccc48f8b0285db542431581c705da37b46f481370dc24bdc9c98de52756200498c937f1aa94bdea848ded201e0c246aa8d1b2a0a128cb238dde85db18ac1768deb07ca5e9c6f196471bb90bb631586e505da403c4be82f3061215ac8b28d571a3a4bd61558146a2cb591cbd3925b1a290bb637281c705da379c895c1370c5a5e9c18295831bb63754a30925b1a2d0bb6372950907ca459409b97511a3a0c24ba986cb2a36053c0a982ed2eba3762315d12b081e54245598bcb17aa2f5c31580930c7a4d42207c40f16cd3f765978ae105322b32593c093164e3f72895c093164e44ac65e8dcd05323164a848fdd9fba5762895c09303a64bd48588fdd2a0e575460c82f30c6644ac6f58299198d4bd60e9863d2cfe541caea8c19249a0bcc106846f22552c9e09b88b1164d4b362c291aca24f1244a494eb5802a171c2e286eb0bfe006c8664c2d877e30b21cfc39f1f360e9c75a4f9ba24e3e6a796d6dd1e594b2610a92b780ba1dc2959cba1255b05c4604527d933a0c4293dc5310bfe48e4938d2bf0b46228c41243a18afe0e823b0c525074a1d84418526d8dc24f5a92bc4232161473e1ba92f6975f16941e896e32afe2eba8b2c3051bd93aee1828eba98b7412c81c85eb2091315eb77910292831a14bf146978a4e14848e7430d8a920f3c62b8c4509a230cc5b3817f0a9200545088c1501aa0c840e493a905e62b3480e807906a6532c62d81512bda308a178d1c1246245947d1913310ba49a20c8c19107c102e692b85d90bae18dc27e84f9002a433c08d84c909d2250434b926d061a02e41789047041d0bc636986d705e206e40df8ee1091e131a936c015208e0bcc2ec82131756093c7018ec124cb285c00581411551380e6248c55184230c43638b648d2f13f418582b71c0656f434b52578dae5692198c5410661494600a8091003948ce10a9232a46f5a249fe463b861e18ea919d6a300f601f44ee52298c0617f489151f1802a2b528bcc02f143928365068015187d1eae2f580f70f5543068578c549c3301e44f6442782a6386220dc421084e106c9324ec793463b1c212926ca01b29cc8bc8a10918758a44fa485f8dba21dc9af86a0889f113cb564123802a0abcbde900d0246230a359c85f0d664c32358c6b12181384e709808ea3bb017478f4e539ca610cc1a7800f0022500a4abd257075a052c812411b8236255a0a5d257074a052c91951bb823649f20a5d1bb009247740a590aca3bb44d48dd9549059649c28ddd257075249a28bac1092ab1052e220811b0295451e27384c899eb042487e46738bfe33d232ec5270ce50fee00883fa8a27144c32e4e038362380a3abc1cb0ead2636031898ca1eb171ca21497f85c225fa4a2c13d12893ffe7ff934e92df25bc12a4f3fa99a3cfa85ed2b304a9120e0d88482921707944855099842a4d8a46dc30111b5423e17f91748cbb141432e508ba3ba4cd2843c2f32eda5012438c1d5101312f4a4947f183aa00540ce87f1085a50123f8c6ed1fb613aa1ddc1a501910e0e25794c128561d2440085b504ae4c6443882748323175c1eb418181ae06041c181910e6a1f243f883bb0d7a2022813ca69052e32ea1e9c04707a5407e25b94b49fb346ec3054fcb8e120f5a78ac01504de4f0464a4eb59e2a3f2c1168fd89a031b943708dba828f051c91e484fa8861722331c663162a00546c285b504e63624ac38bb71a7a1b840e38137109e12bc6c193a912fa16847f38c448cc7198c4be93a9156925f6184830f1ab5198e6c48d3d0d322edc52c85b512fa311475a8d8527020a7495b8d8327520674a2186631a023ccc1a5861d1ab53ad66228a590b8e171480f8eb5052e32b40398ab4a03f17fc3294eb58de629645db81c91a7a36244be82f31a02361c6ad86df0c5a3ad448a8b152d460bac6be83e5038a360c4e38d7e9a0334f446a830b162a5a8c68081371e3e0aac9e24fe783a601745d593012b964bd22a9c46108be154c1b64a899d62270a4d6d3270339269e080941312a50236046825288234c2c239850b015a104484c81248eef4c244d6474f9b4635fc2dd8da68ce70eb404c9209134e165c1d68673094642f2386c3ad0f55089e1d98226840300fc290822f0e6e50d410046ff84ee12522bac23500a600c4041928324ce47c42de81cd0e9a1b94ac18a8883f3085402e40818452150402880310e6e1d3494981f90e9e4a9c3a9870d0a420de437f80810aea) (q (ReplayFast.packedGroup 6 0x1bbc8d087650c86028409a92bd2752099437791a10c561d92132c1352752028495e8265234218c43b2cd1714e22f446f287bf1aa118c60508135257a18c4321ccf11a3a528c5ca463184ca028409a92bd234218ae050878d251909969d4826516662c0c271cab329462cb2132c1350c564ea405092bd04ca2e545e98bd105ee054437494251569099609a93a901424af41328cf11a2e528c68e4265826a18ac9d480a1257a05441328d51026e0bdc15580f31d5e525c735426582a204d43158327036a4ea405088eb04ca15f42c18ab5130e137c03c850b0caa0f5409b8dcd10f63a62132c327036a4ea4050813504ca024c09b84c912320bdc84043d58d22160c4d44265913a1a3a12dc01f04c9058e32189b68143028412b805d04b6058c11883d48143096c0b180a1026a4f0477a83dc84b74ea40b1c1630eca096c271856d1606355c5d4863107ca35420b1c05d026a058c98081d301be138c3348311014223ac59780cd019608146f58bd302b600a4bd385f71bb91d963b2825b09c615b4372805d026a058c98081d301be19a418888eb019a032c1028b3317ae056c4c18631026e05fc2fb8de7092624f23b2c69904b6138c2b6805d02c619a41888631026a4c040e980df05e623ac06680cb02b6070c10281890ec90816102826d2bb91d9631684932dd518c602e813502c64c040e980df09c619a4188825b014223ac13b86f507a2126c994858f08de0cac796861d05c608146c888250c7a55e4a9481c311be53ec20a839d1e7a03347cd803d03125a34175879f2c0a44820b1c4e30cd2096c17980a102c640344ee86310c5a1f448078a7082c7028412d84e30cd20c44179829d165e01dc0e68deb01422cbc27186690dbe18b40e28dd702c64edc0eb8bd32f4e2c9c4b08ddc8c6329dc14e8dea84b72b3427186690a9231947ee8b6681431e0402e86f30eca04d42ec801509c619a40508327036a4e5c12b826d0c62448c12d8b2b0f6e03dc5388a7713ee1d2452547b79e761edc7c44a738a664dda3dbc2cb1e460b0408f8f708c6318c4050c6f3026a028478a938c81431d9409a80a106fb4f041eb40a180ba1d9c09a86f3002a1d947c7826704ae17648b6855b09c619a4143831105ca1b7434a8323038605e491983d7156a02841a88be706fa3544a2687b68f374b74954476580e604d2271ca730eca29dc632829d09c637aa3b2c4e30ec91dee2ec931512164efa271c79b14e604d42ec84e30afe15e44758c952782520c133890b25123f3434e92fa8ecb1e6c539877b0c560a745e98d531a9a1d92539c79b09c604d406f83290dde57540e99301183219fc342932909361b747cb8984947719649a1479b98c6138c3cd899f802a163a3cdc13514ea0a746f48073281d138e09a84e318c637b43cd8a75053a37a472d80730b6a37946aa942b17a91e6e2718c63026a005411f805d17aa4c0424d8137166e3cb2271d2b709c6017409a879b2656267c2ee92aa933f311402e81352656075406f8b67159a00546308c59200e507c09c8ec1114209bcba3479b89c62b345b381c718ca317c257899f0f363164a60813910024c649bf8c32933f04d49ed825707a91e6e2ee813489c7138c3bd8c648f0304d403985488ef72b345b38c332946317c9d4830b0e12308c248950489c7138c315829d1bd62cbc5e98d53039a1d963b28491095e1c246f14765965e04dca5a94b30c5e3462315ca7713ba27dc5258d4d026e18aca5a94b3147618be1548fc88c571244257870914e1138e09a839b9e2a2072176d2f107ad04d61cd813505da005453b8cc7052e31921cdc2ed0bce267c37984e30c560bb41cd8135002a29dc5eb8ded1bce534c68e87bf1aad18ae176839b026a37b400a83052c4a200c3958a7717ae362403c817287372ccc09ac39b026a2acca518b02861b179c4cf8a72826b0c3417685e7133e1bcc09a84e3861e16143b28690826b0bb4315839b039e0c34379809f17aa18b418281350fa2138c7a98bcd0ab619145ca9237061243dc96985c7040518ae176839b061a27fc2f3899f002a27dc1f28a7314e90c361cd82ed002a18ac1868a1113ee0c04bb1430d85da0c34317839b0c5604dc3718301052e5454656439b8f361dec317839b0c5718ac566462f96fe0a5c5b3439b8ef60e6c3cd862f27520c2c17981d7026e1e046468c9d224e54123c0c1cd052e308c619878118891dee1cd879b0c5e4ea418582f305da00545088a2913ba27dc51d8a4b2466353409b877a87371e6c31782ed002a0e6c65f89dd201f27dc59397a72c8e29ba65fc79b073618bc807862b052e2dfc59397a72c8e32fa807cb67159a3f7659397a7261118be17680150c5d1e6e17685e7133e1e6c539c30f25991e6e176879b17a22c9c6f286df002a3e3c8958b2c8f370bb400a974529a60f3c3cd8a3b14ea05c4525479ba3424ea4179879b1a362f546aa8dc502a204dca46479ba3421e6c42fcb9522ca2c9a3cdc17124b62ea2317ca7118be0a5c660462b85da0054570829713b90e6e176801514ea318c14b8cc485db0bb41cd8a73254231846f5862f1bc618ac5e9462fae8a4ea46f48309240518ae0e484af20aa37a4a83830f165e06cc09b8d532966541415494731a310e6e1cd8cc707360bb4514829d182a2dfc64e94a319825d149d48cc5061205c4646439b85da) (ReplayFast.packedGroup 6 0x3762211c4d1099637dc1fb8dee84ff048477f8a2b075a169c13f83ad09a256a43e187fb09721c046b68eeb1d160b2c21d8e7682433bfc20a84230242383480c93cd1d9104865158eff156a04843accec504ff47cc7904121882a10a473981210a461344b7884e70c664a7c76d847304fe1d6255acab51d8a00e477383b3107d2ad620a80bb1dcd2a660508ea294fb133c2658dd494f31344267968e94ef0eb41d98ebe94eb54fc76844239dfe108c20a8f95279a3b1225dc09909a213341d58a99097528ae1978efa933f0ed425c497b9d023a2c7298e828df7134426684cf1b7e37041fb8dbc8b4f028474e452b874e13be0508ea68977133426583ab09750e661658e80865f3bfc1398ea707320cbc2d290bb0e26003cad1801327da13bc29b953912f628acb2384cf09962a3407b8e4a89df490472a82cb1cad0cbe1398e5d1db60e6477f8ea70e26030405083ab24824fb420a832f1dce10cc779432f813213442668d6d0fbe1f643aa87c10b3e0cbc277852b1cc608b4ab2452b859609bc73d4479874e3004974954087333a9c79a85a701420e9c76d84791d7214ac77b85a51dfe267c2d3852b08f23a9c11c866d0df63b4c1df83990d1e13442658df12c8e38022d3c4791dfe3adc1638e7c8a5718a47538f3508f23bfc2d285a714ea3adc75f8e930b3e1f1c3aa852b1cf929d675380a10b4a3cd4525c3a71db528ae84b94dc8df70dcc924835c88f33a9c13984791cba3b1405085df87623bca23cc6fb1e690a1614285df08f21a7423a8a748df73a9c4cf90f5033a17142fd85ff0c0228ac05080bf0df6131400a801b1dfe134426683cf26a637f43168dfa8df7134437d83cf097a2f6237dc0151dfe133c2658c0717e618b4af186fa9457005400d84d1099e132c5158a4b150a2a3453f83f7050a177c23c869d14eb155c49e4a4b802a0f3c25e8a789457005426884cd09962a541e78a7c933f09cc77f8ea7133e3b12295c52b136f08acab2499f9c1a397420e841501420e9c76d8f9d1dcd22661b9889912fb4b9c1ae497b8b4a44624bcc37306b925861eb92c509ce3b0a029c4d1099e014c1ba835e92970e941c44945845a4a0a49ed4ed207923ae879944b24691f8e3f1923090f701e4202941b02dd20ee69597410f351fae37886048bef42a4866442f826e30dcbba8c24881f10bc2079395182d103e5c18cd5081e17dcba28cce8bef2b8c25794c110024c642368c9e82eb01e40e68803100a1cac390817503521012217ccbd1706019c515842f199e2b8cb2c8cd4885f2b8c0338a2b196201e43848491197a2b8c0338a2b0cde2e0a207cae319a6024c31e8b8319aa18b409b90b0840b156c237415d82ba260a0a4c5cb2a59051e08980a0824b0ecc05040678016019c0928cd3060a05240a3832919aa10bc31693a9199e56c41f2840e82ab0aac82e41478126052400a806719a2049466986e500160c1431e8cd50c5a42c4658856b2442450c18482bf028e323a0a4c09300ce305c0a4846f024a194c18882dd19a60054668856d0c7a583a0a4c99f024b019c0e99315191e019c5c18067001604dc0e38cd5193e407c65e406783a6002c00a80df02920494a8495d5262a0174179810f04e609b48ed95dd11ea2194944806702f2055472f8a172f2604dc5f78bcb175a16ec155918d1efa08b487f41f58dc24fe20aac0b700ba56eca0f84272e921fac5dd41498292010c023810e824b037c0e9800b107621ec0aa810f024a09b477a412583a6037c08780cb019a18f42178311142e08140ad89830bee0494263889d17560b947e581f525e1055602e92bd001621ec0aa93a91289055606f81d300ba4af48ed832910f618f400a842d1cbe57cc0aa489d802a227243dc0150c7a42c4409887b1dea09bc136930120ca0ca4ba348139026386a43dc63d002a21ec44ec329280a163a43dc63d216238d406f887b00ba0214a2b81e10f9a5aea43dc63d002a50144bd90ac90bf01f418081728f6f037c195952d0f9a402447d478d842a163c23747818a4e4f8494146fda05a182a210d01b084225e4858442185821bf220dc17f0631106620d842121621064852477da6860fdc78247658b761a649b44643884a495a315cedd0c5518c616390b08aeb3da481c906120d23c7c34b85748c572d946298a0f18a2312c565964103923a922b9c94b04d510160e69428868b0d142b94315838e5a9a186c1cf038e2f4209ac137055604d491e42cd93be15aca2a4163801e007c0b1425b801e096a132c521222104b6202812c826b0aac0bf878b0f0e1cf43be8791031e1e841668af7062902860508135257a099400a950923420c346f58d571bda347437297510556379c91e93a90f0a25f441c856b2d350c36a84830d164e46843158cf11aaa0f943188d508c5754243158d1b2a0a4bdca56462b87ca05c4bd387651a2d0c365ca8bd5175205c45eb4265861a04d405092bd04ca0c3c31580a1026a4af41868265061e190c53b8d571bda34743df8bd68c87028409a92bd0c86217c68d4765ac8e3452321c6311aaa2f54b3095048c6305c45d48b272f4e591c6a74265861a04d405092bd04ca4ea478a89690c5718ac3b2430d826a028495e91a1061e0c34132462b814204d495e862b1a3634741f28b948c575d446aa8ded17aa4e4ca824265a752028409a92bd04ca)))) (q (q (ReplayFast.packedGroup 6 0x379cb848bd0883b10741a181ab0072133c2658443087a0cbc24384890da206e49a18dd4883b0d0c0d58039099a132c20e8443065e376a20ec4cd09960d0c70880371b520e2619e8dda868700e424b8092865f00dc72e83a707623b7a0d5c09306860cbc062812f00721334265843d035610741c483bf08ba117c36881b90916376a1c4c343065e031401c843d025e06ac1c4841d89a2133420e83bf1b820d3ea3d86cb069d107622e8daf08bd06ae26884cf14fa36fc1e88d7f14da133c05081a1035606b443d8b28865f0d0c01c85350b4a11e4214843d083a005400d832f1f0e26cc0d983bf09d60f5a197c0371cba133c265832f0bbe3752197c0151cba134426783cf065d11e629a86010b9110a601c85a50a6a42a42e4439da4723bea1cbc3b31df50e2626884cb1b85031601b8e5d07660ec47814037818a3b1401b8e5d007214e41a3843f082a54e494c8e731c963bcc77b84bb06ee3b6c85d8ed286cf13342658ddb1c622fec05f8a95002a4a0471740c59d8a03141b383890b6209d21c4c0391d8a14e40628367068e4a94007801307120e5c13a839d0bae2bd42a693670de623721c4c6810cf618d42d483890a2d0e5e76280390a7203141b385870713153457a827486cf17fca0840c580723b1429c8e5d06ce3a840628ee30bfe49c495140c580724a647378fe91dbe06341da92ed1c8a03dc06287170ea64d34740436780724a641b38e671fd20d7473b4367807213447f48367082a10e425d8eeb15361f643e095a90b3e3c0c1378e9a86cf420c01c435d875602821a7c6c90ef901861df806112c10cbe5ed8dbf017e29ea01bcec5006e397401c85391fd20d1c94e896d00260cbc739818d1de50cbe01c8fe90a72134426684cf09962ee45e08bbd177e1a6c1b390bb147d02661cb834e806f3974097803925320264221832f006e39f2197c0390c461afc26881a703421adc6c58bb92e12365a01bc03908860cbc94c83bf1d7e00dc76684c90072110c1e788f0806f00dc35f84d1034e068435b852714ee0e2494f8d7d0f8e1c64948954c8133397401c929901323a7472e8ec91d9a030e1da80a0813300e494c8e7d007214d494c80370132179c2ff88b90b8a262c76585171d3a148429e907b1c3d026601c853525323b2425c819d099a132c04c83ab18021f1c38c80c304de3a4c74e8fd705364ea46d84343aa8600e2197c039065e4a6475e432f80720cbc1ae853106861ed43aa84291d9a11e42ff84b9aa8e3afa1a1ca7906863a344118e4088530cbc2148e4108123adc73e8527136e3a72214c32f1d3a4d3473e435d865e3b2c1ae87b50eaa10a223cc7af0f82167c1378e9288533b2c74e8e1f1cf910769dc8038865f4a6401c414586ba0d0c72841198c1a04640a2414d8b4a18a2063c37312fa031a05dc5a3114500e601c8e5d01763c8477f40bb99ea46ec20a8e4b065e02ec77f84cd099e10ec7738609029a424c769432f81764e9c77b414d81760cbc77f90bb23e64f3420a8edb1de6053477d434389a2133c52f414d87521fda05dcec501763bfc706814d01763bca0a6ce87065e3bfc01f814d1df509fe44f8692829b14a41d78687097102ee76280bb1dfe05347258033068639cc13f841d1b5a240c773879f08e64abc9908053077e3b4a20ec37506f23b4c0348ef68687392c019832f1df63bfc214837506f23b4c77b854b19ee3b9c20e81211db622ec1df810b068510a677f8dad19ee3b9a1ccc033007a38fa1a1c47b10fd01a61df843708f60f5c274806884ff0cbc77f8efb1ce63b6c01e84290241053605d8eff029a10742148ee719ee39ca0a6c32f1df602ec0848cf51ce600f409087f51db504864a592e92d1902ee72e80399dfe28ac05d8039076620fc54c8eff1456048405d80390a460ecc1a187a50ff6267c7798eff1456048405d814d0072148c1d983430f4a1fec4cf847904fe0284750427f8d8a13340d081ad0d6e132c23986fb1bb636041df84e9079e0f446ee8a6f0a0e317413f88991da509fe05086c50d7e133435b85f51056541c413934b1bbd053601c852307660d0c3d287fb133e13340a68ef308e637820a6c52308f23b6a05dc0bb1d8a3bfc21d814d1cc60b049758e68829b3bfc13f8ec501761d6421d814d1de604845158eff099e1a8c1da899f0ff62084165885b1cf6169c1f840bb9d8a09fc0908a2b1dfe02ec76b8d6d0fb21fe44cf8edf23e605361cc8e6e81773b1413f812114563bfc26784cb21761b0c0a680bb0cc21d3c6ea84cf09961f0a3a7c45f08ba3ce40dc86d1091647cc7394661a1761a6c33040bb899e4eeca2b80bb1dde29d4723469ba9ba1b2ca3d4661865e048451580b71dfe198495a82748cc3133c1e783d10e9e19845368a930b762a3a330c6c5034206b435b84cf0cc237646e38dd70d4612f42838eeb1d161f749044661817e2fe42dd8bf4829b134426684cf0996053434d8e211bea0f3c71185bb1c49053685d814d1dce35b43ef875508be11740d986cb0cc213ac8f98f391cc639b4163920914f239ac10a96171cc91b0e3d887010ff635b44cf897b1dd60b2c8f98e70829b53b426684cb1b5234b49b58e31169a1b0c769814d0f6a1ec43aa8701241235b4741414d85fe06840d586b7099e29e40a694f12a7e52fa3e1ce2b17e616ec05f8e27002a2a322d3cdd107ee) (q (ReplayFast.packedGroup 6 0xcbe00a97c884d7161431e4221845a088481a4233820e04347d0421b803e09aa0f8c8af041d06be8c690ef057e41aa000c001085d06b6000946e8357000458341a7800254d20d0c0010e8103ce00080f2831b0004406414d80021d0a0a2c001035d04e60008706824300043a54119823246748704119807e00ec82f40c7a0be418c1d2906a818b0a1c6b340bb80b20b7458d40ada43e441416091d68073268c7638643215500de01b8db5178212d46cc4037894e4a2c6cf40338aa60daa002c8eb0fc5000e2e28672800303140018001006e02b477d8005002a13bc1d28edb208e10da002c0ad1df600cc7798001000600e400280bb082a110c21a8e73023200f41df81211db502ee0198ef3007200040018005018e046405d84c882330004001854b137a41c205dc0331de600e400186810176228c000854b0a620f4400d869d098d031e0198ef30072000c34080bb114602b477d800109a2133496f814d08ea13a41d29341078e370205dc0331de600040018039172e0f1403283d720e223ec2748613086a257c47240ad800649ec01c4033800202ec27740038066046401b8039018a031c77b8eb91d0e0b1473980ad1dce3ae41628e7306f2105c00140c79d0e00cc75c803700720b1415c8e731d66011c21e9450817700dc1d183af1db63ea477d4033818a046401b80391dee3a1c0198ee7018e39cc05d8417015902ee77380c71ce60de40014033806e00e401980bb1ce500ce1bc8039027210542128ef3029a00cca648efa827321243cf82bf25263acc159812b05a252547474119818a04e47258001006e010408493df04863a3c7538e8702324b640f8400180023b4a09cceb91c96031477b851f1d0e00fc119811922c61f1a08cc03700023b4c6b48edb0b3e252c08c40c580723b1429c80c4822341f474240c7883e2f8c42440c5806e4b1c762403390fa4ba44a540058a62152c2c340038a3e00cc1a0879f0faa00dc26684cf282e3a8c1f781110d2500060028ee70072184c00180c7018a0d440c281390342069c0a284912b3a05340008efa828b031c09c8399000603141a88185028a4abc3cf81ab0a3e0d040c68e728357000c77b41a7818e04e41cc8003018a0d440c28145255e1e7c20a83410a3e3bda0d0c039017600da063c0c7006e010400280391dce54ec73940c78272000c00280371dce3bdc1b98979018e1ebc20a84250f820534000859f02333bec1388e968177011ca9d4053a99a561c0294003806e09cc0014053932e14c4b1b80bb0a2d000e77d80030652556401b40038ab603140d08ec50006149402983af0231014e20a8003000a00e40d3839906821e7c95780531c8e10d472741a78072110c21e8eea834304e472580030002149402992af0f3e20dc1d780051dce053601b8ef308223b6a09cc0c51d89046e018821b2505046601b80b70d8a13440d081ad0d6e132c6c18d7b01420f3c1e88d8514b2502c2fa4003818a3b141ba8e4a800313442678525074a252c00192b106be1e7c00040c5807214e4002803724fe10e47734005806e00e4a948ec5006e00e4002841f082e39cc056c11b1de50016002879f255e02b2002c4cd099e031454d811907de0fb400284f106820dd401b8e731c963acc02392d70f52270a062c7d70f5a02b60298a7912f200dc7258e8f0f3a3bda01bce5d006e069c09c832f1da602b4739841f1536031c3808ef70f4a21340a68efa815b00e409c81ab018a13a40568ee6865f031409c83bf03560a1696284e709d211ec82d40ad88e602b45a241ab8e1203120c6c4251de504e676d8e5d0a5600da062c037099a132c0628da90712133426580c51c22133426580c51b5200dc72e8ddb076204e426684cb09a203146fc83bf099e388472e80391de610d49b58367029a06aa09cc0c5099a132c6ed84c5065d031626884cb0272370c2678dd5050a031424880390c461afc35b818d078a0cd49678d511a2e379c354884b0f1e0cee155841a866b10d423a8459228e1b720c6c0c50072063421a84c8831b0cec26884cb0272370c2678dd5118e176c19a818d07c10cee26581391b0613446e184cf1baa028406286c50d6e11cc1c983c1077e53b468b936b1bca06346f1856b11fe20b4596883d2d35063626584cf1baa266c01c89b309f213f4298877882730a1406280371cba00e426784cb076602fc19d85e7002a270409c818d15190cee1eb8e5d006e0ecc01c833b07260e7219dce5d149600da142c0c5006e397401c86c509a2133c2658bd117e62f7447e83b3050a280400a8c03157a2f0419e8be9086a51845cf8ab7180a18dc9b595031eaa0efc36c428589962f4407783e11cba00dc1d984cb11fa13445ee84cf17e6031401c818d9df6175c29a86010bfe171414240c5806e397426580c5067606342ef8bd08677397400a80370996177c538418d9cba02fc05083971cba02fc1a1413989a2132c5ee8dc3017e29fa062c039099604e40c680c517a1063609c81a71cba0cec0508eab031a399a19dc039018b0cbc0628393247104e60d380371cba13442658bdd1b862ce419d83b1027239da1cbc18d1d550d0e05081a71ccd0cee0d38037067613442658423089237ba0d5c0371cba133426583971bb5069e0d58343083a069c264832e834f04bc1a184cb083a372c26580390c461afc0d381a10d6e) (ReplayFast.packedGroup 6 0x7f607480b90b1105764b1809e81d30ca48968089865200540ea808903aa0f4436680150172089413980e906560574a1b87b709d505761949405049503a611280cb019a041405c81d507a2151c36b8329002a03a486a957b0b1e4c14be394f3049609dc0fe8293113e0572074c225020a0f4405c81d506520054a02889d0a0221dca1b80e904ee09fc149c1d50526019c9099194852710547708192844b02e40ea83d10d9a1b5c19480151c5250dcbe394050d1906c627680a082bb00544c18e292f9e1792074d5bb2bfe05840ae40b9802a1b344a093a081135f7c80580890d0a5012044d49307224352002c005002a223c044904704e625a408a97d32a61022600a9558800b09cc00286eb0c0a58c413986eb000a18142eb97b10ba65484983881d0362005400d82f3208e0224be4922508de1a244d8941f030a2d946248c4502821cfc05c93d91f92380a002c0050d0a00542fe95992f920d8a002c335002a006c002857f0af21bac4d4850b0bfa4e9c0d8829324a100162fe93a70afe15e400a801b000a0244074801d114e1a74263870881d3005400283cf0bfa15e400d8ff304e61bac82393ef03d247a41d0826d0afe1bac333909506161a32002c5fd0afe15e40d886eb002a006c1eb8b3d000a03a41128655052626d2002c1b10bfa0f5c7f993a700ba2cf42bf857904e61bac00a801b003a229c33f869d044a12fc1e681b5037e0f4c01c8cc9000a3162149c0e90b5216b41e193670cb60a4c96140e9879a3f840744209841a3ffc8fa4037806e4702031c063041208941e6426b9682468a0d8c0152f9209cc983801503620f3cb8841b184e64c1c1ac86eb002a006c0c883d92a6215fc9d3826b00d61a1445384510d3a1312035c6eb003a06c403586d127690d661ac80152b310d661ac85fd1fe60d8e32f898486b30d6413986eb172e18121acc015208d0cbe76a8fbb0c0909ae02093de800300045b542498da219642a741b18afe0454375801d0d1a24249b8408d822a00540464115822a06c40508248822b06c4050826b20ca17fc8e281b10b02179c10a90e900764b1c7f69467241213d42cb85990e9a46d48b987d5065e471c4b391c11ca60d1c1f891bd082a0452197c5e7036217fc8e282150af6160413592c721d23fb400a801b28ce164c9fa851684d7468c87481b1042a11a420a826b19f10926124832f049606c42ff82150bce47148748f67077200c47d992990882471c4b391c0849316042c2824921d2465c16382b9238e0d8c8c342258dba1a747f741b1836217fc11291c523820ebc1da91a3274e3fb2112c359071212f41128359036217fc8e2936f079e3fb41d692a510de46d2112c359036216042ff92c7044a0f3c9904389836216142ff8015277608949b788bb0c1e3d6a1acc1b10b0216142ff8215002a0d64963822507ae0efcaac88bb17fa3d6c92184150c1d0d660d885810bfe47147f690e926de0ed41a593bb2382419421f890083630d640d885852d121bcc184881886e30f3c8464359802a5f242c0834b036209142ff82150bce09d41ac85b1256a02cc1a1d48327e503966168437077e003400c816107ae11ec27480e483631614b448603036223741c441b183620dc41c983430b024b1c00a83988687160496381b1002a113426483cf0686556400e438983620dc41c485810b0a5a242ff857b002a006c28b826d0b661a743fe84c487271614b4486030712005400d857b0b02185c28b85ff04da16cc34e84c5079e55641a1824a8713180c2c2968922ea092c1a183c30bfe092c054940d0dba16041e78015208e006c13689770ab213121b8c1b10b0a5a242c08371254a0d2c32780110c0645721b8c5ff09da15ec2c085ff04ea06c49b383710ffa1614b448603202e13221b8c5ff04ea0cbc57a84ec83631c241c492ed0726092c9528011001a4eec2c296890b0215ec00a801b0de6529c47481b1036a0f5c9148777137e0dc44c3943d08250b1685582c522650e4e12280150726520c95d81b5094a0f5a1c9c5ff07124e9c13a92a50022003c9dd858106964bb42c29689002a1bcc384830927e6182c7f29229137e0fdc24995c30802290a1c4c393071216142c080152f9219421c9c5ff01b20054be4839287330cbc87e801c872f142c30d439388a200e43848b3f1f810e262ff80d8822b119c08a437380622c121b5ce0506cf4d54a0c8aa086bf0b1431843518142465a1a1c5850b0259d419ad3a907ad0cbe0498343066a0cbc2c285812cea091c2ff8215069620ea1a1c335065e16142c096750bfe09d412b8eb10ffa0d4448783431eba13644988749095e4cfcbd58b0086874f9ca5381b50ffa07ecab68e06866b0cd47d9832f048e17fc10a85e706860d6627680a11fda43a48e289bb23690d0e09293c90bce2ff4b349613218e0b3a092c45b27922ff4b348125059d0cd62ff85850b02091cb3a832f082a15ec10a801504ea0d7c9f383590ffa1bcca538eb1036206cc487811f066a16c417483432c9d0cd620a80150036179c19a92f308820d9c1b59255204644cc93583f323810daea7583051db10d9e7898f991e863e9c32e8fa286bf0d4413a43599f06483c1ba834b24150d469de94a7036606d475887a9249e261c6b34343869659a4b09845b059e0d061d98468866b13b45fe96692c2611a47c68359244d))) (q (ReplayFast.packedGroup 6 0x14cc6944291822a087c2ec937714e614c408f88e925d6064c431823103d631bc568421f8bb2005400d86eb073617fc2bc857f000a0e7410f89a907321f142d78274843f0e6c2bc81150bb2229c039830b052216bc10f42ed9552274c56c8df31591087e1cd85790afe005400d85d9114e1a748b686eb043e0bb21cec5d90dd60e6c00a801b073a229c2bc8115073e0a442d781950c2e19fc2bf869d227a1a1403984c3081a024c20c800b0742018c85943a1986e31c45b59505184908460c58210873f0c2c1cec39b0afe1bac2ec83990cb61f1486586110c810e661cd857f0af204542ec82911eae07041338fcc868b08bc2908344872f005400d86eb0b8e17da1c9c09115522b2c74f89d28723075ca49865923c21374344843302c10d8e56c94fd15a90586230845d02c23eea1aed31515590cce1939315283901160228b4701150c368828fcf22020d7486f427f800a2222029c5b700a5089631e95012d9908260bf8208842f1324855420dab620282104c0c90141043e25680a0815f02fc050408982721c2a031d2c9021e0c8c044810f03ae0f842ff85790afe064400d80af042a0174377820904fe08649a7820f0cb6005c03142098af215fc10a805d04324a243bd9130821f1bbc19393150112006c057821500ba231408783cf260e175c2bf8005114e1a742628493042a09d40588932821f1bbc19388c50d0a4c540508089015e085402e83e110ee13ac158810f114e402c1e08f112f922612087c21510ee4d7c02e86a1097a11f49ee80930fce085a044c0af042a01740708c192baa074c0878089114e4ca49a78766815f08943778215041a4c1c057846f0c0a4e3410785d3000a005c9f940af8dde02bc112820d061a15fc00a801b260e085402e8219269e196c2fe8208861b02bc106822504ff4c1c3778327036a17649cb8f57002a006c13389b50d1902be1068015192a0894106867f061615fc00a801b260e1bbc00285fd04ea229c05783230b5e4a6c43f83970329085e1108f1b042e3c72106c27f041a085418586ef00ba0f6c17a934f19910bd60e98e29011209b4994902a841b08341ed42ada79e3cb2106c2f508de0cac13f830b05e61bbc112821500ba074c8e6828d01420c340c583d710e2507c79e82ad00ce09dc14c820d1b3659fcb6c42ad842a017419e833906660ab219cc13d02822ac2199cf2d045e316a186cfc52652082a17ac46f04fe0c2c10a87a904160f6c0e980df0b810ab65e18d471a1a1b1c6dc4293855a36e213fc6ef03f90896050821500ba1bbc1eb81d7262a08942ff807304e611bc82091b904164b0c4d2839f031608bc23e8fd0844b08541eb93a907b609ccac385a11fcd07f69d0887882eb006c8d6414da8a60532098c293172a2edc0a48669014204c44fb801517a60894559856b04fe1bd4ba98b670b1e03a603e80e88263052409882f3044a05d43fe8bd082eb0524098822505e60a4c5ca8bb701421b9c0e8950d294e2acc40281b500f20c1c390810116ce03544a88b7e82632edc0a480a102622f44373950d02ea2aca098c0ef05262e545db8149156601e40988bd308ae07f45bf8843257a1cbc3918b67298a06a41f3413185262e5405094d302610a4e55981490c9a2edc05082ff05262f4c2b5967b0e2219dc0f689f7108220bc17a8b7f01be0a542e588fe85eb2edc0a482ff05262f4c050864d0ad619dc420882f0b9e23fa149c149002a27dc491872d0e420bfc0a8829317a202840398b7f01aa1012149c14909b61b9ca12827f13ee00545e9414995660d8c5e982f505262f541858b9502a20bcc1878b6709b60c3419989f70dd20284b5492972a36200c09e878917960e445e6950b067207b41148b7f02922aea1c8c29317aa0c2c5ca80a1222a2ea415782ab230d0cce199829397aa0a4c5ca8ab305ea0d8c5e986e92baa27dcb1c8bb685272f5414982f506c62f4c26d8ab3061a5aa4402872110061cac1c88b6700ee0f9c0d4842a87230bd41b18bd317aa0284a8492bd13ee2dfcae385cf0ffe1da41c4c84703da3f1a1b1cab306c60e445b38389002a024405083011ec10e4617a801513ee07440508bd715661b8c2728bb7100a01e4390810101aa2dfc95e963917290e2600a89f700ee2aca1b1c01513ee0cce5ea830f16ce2acc03b830b172a054417982f529ce1cac40181d109ca2f5a17acbd517a20bd41e78bc9002a27dc5db8ab300f20734050930f0e3e1ee4199855b27962f3408a8b670e361da40398b7f0276254c5ca4333802a27dc5db83cf17922acc03c81cd01424c3c38d87c90ed201ccb298b7f172a0ccc4a98bcd16ce0c3cac442f597aa2f445e982f517ad0d6603e8f1e85eb5d145b386e101422ea4384869909220d649a286230c660b4c5e58b95097a0bd41558bcf28c6526c5e687930f2a383c3c4882f1566156c0a894b90be90d66ba28b6717521a6437080a110aa212c42987230f1e20bc5db856f261a17d45bf85cb0b9a2f24a1383d1156610144fb4293abaa27da0fec1fd0a1109fe0508bd1061a0b32112cbd3176e0bcc9d480a117a22acc186830705fe277c5b38b950b9e4af45bf41fd8c5a2f5a085c26f27b503a602e8f6a81730454127405f80be11ba044c08903fa0f5c2f180b90d9a1b5c19480e9280a1a3404f40e981d2126c082810b0172005443b8fa11309) (q (ReplayFast.packedGroup 6 0x90455d81a3288a2e4415f86bd06310d46a84805d03a60bcc5a48549016e581c9e8427f802a4c149d1889c8307074c18491cb049e15440c14271857e3c7a129d2b50b621b6a128c5270fe508c6298839e8453067487a834a840317c499280fc83ef0ce458c41d5860a008a085d20700b103960ea81071101025e179890511dd008e8cb80a100463e0c0f59539232e440c0118f8303d6482c07290052e8238cc1d392110b4a01849079119012e179c2ff820124310396972920b00463e0c1d2921102121fd204bd3a907c101ae00a8115005b0074148904727dd008e04b802300d6486403781eb06a200b408a827e805b07ac037806b2432025c07294692416486c1d29211005a483c2a593c90496162a016d103012e482c072921b0a5a01bc11891cf01de00b2072c2730045025e035830d243100b6011806b24320e941d79211242e02a486788bb281a41fc45192ca804701ac90c80230bfe440c802806f101608c40859177005a2d44bc2830d241614b48e7871501ca483a016d005021645dc04b806f0462465c881802d00d648642a5854d08164544b6a81f682371064b1b410b84de008e0359219061a486cba091972416440c293900500d64864037822d01ee0fcc3cd91cf2422008c9079287086d03962a5920b200a38cc1d380e5242101ae114921b0a3607ac085837904a2482c90892c700d64014016842e821708a490d811b22a2156c03791031136203c3a987a7021601ac90593c310fa094a035c229243607ac9639005075a01ac908410b8ab601bc44d822924364aa412a810a84a7483c9e49210845316d42ad806f03d608a4963900504aa0faa114d20b06f2156c037889b2206046c8a8880f25521d34957822924224f2490787470b7a4b84ada4229a206203c3a687db0ab601bc08d9151074e4014138919704aa21b48bb920f106221cc3a3411b823608a490d81ed0ab601bc12980230825046e908854104a2465c209921b0a3655ac40d87550236440a209d10300de465c0288521119a21744059327241509461bb8379241e42ec90542298ab607b4209822900de0944011810b2551104e03783a524160944085c1eb258e042a1f5d21900463e0c0f5921b253a0fac0079103242222f42af880f241e0edc91643eba20607ac90d83510756485c9d6907f1fb6104a085d0050046042c90883ad11363112085cf8324324014035d0bb248a483a011c3eb00d6008c085921b2482440c209907e8217008c90c921d0a3a01ac7c18377241e42ec908810b200a00b41d6842f8f56465a011c06b0046042c8028f8324320ddc90790bb24223fa490b83ab08210fae186806b9f0607ac905837506f210bc90792190bfa01ac444410b9f0607ac085920b06f210bc13f9218821707ac963402383d6008c963900480473e0c01680ef22060c3490c8377101e483c3a990bb0e2e48441f5921b04de45dc88181eb253a00347c1830d24320ddc407920f0e9a42ec5cb87db2422042c4189131004510be0f5837506f2483c9c7921888570454214c29127dd109621285ed01ee3fdc1608fce884b286479d4423864e1b34435414b829642e220fc03f25c500f601e803b0b2910760e381c926d90d3e25e834e88235a8c91987a315990d0e28184fb073d0c3620885fd061a4e9c1a19307083a0fb67ab8274868710441f693a907ae04541868533253a003c9d3937701c60d0a20ec4110c060fb49d483d70bfa0c34299929d001a4e9c19381b5022a432c148824927de09d457a83cc88230fb49d483ed07c229041f095090821106eaff8460883354642c7441796b236dc03c8aa2882310641f6c30d0a664a7400793a7068e0e7cb3a85030a8e0fb498e93f287db14cc1a3839f0c06232400a9675061a4a7400793a704ea4564a184347861a14cc94e800f274e09d41a388a70bfa0c3c80543478da650c410f8e7526390c36462830d0a660d2c1a385ff00a642c494e80130822265c00892a32822529419b95170cb60adcb8243478a660d1c2ff834b061a4a740098411001a54e49d3854b2a7a0e7c28b865911ee1bb41f095ff26861184ae4849321550c36299929d002610444cb83470bfe014c006953906964e9c20b92a3118a5044a52841b2a7a1964a8b83e12bfe4d0c23095c909260fb4186441b80220cdca8b865b27e11066299953928d1105e29985ff00a60d2c462841385960d7c90e44118bfe16da206c3e107b6545c37693c10cb633fa200c4fd2a7100ce1e3803287ef15c444243ef83e211ba1f6c2c9227d0f4e00a96d922390f164ab9274876334bc7d8914524f2474c8c0916f0062014413c8264874709ccae543a18a5e09521cfc58d022a161a1cec1c911250e669f3824a859f045402e42918de604542ec83990522010c7094291822a0e6410f82910a624a644444291873217fc1ce8399002a0a44075898d2ab60072148c3990522045410f92bb14e6126c2ff8af3043e04549bb81eb043e09dc2f38edd0aaa1ea496980e724ee584c167823119c90e7600a939704ea06d40df83d287330a444c2811500ba0e7400a85310bb2237400d801d0a9a0e621cec115043e1764539911f05290a4608a85d905220e743058011003207a4952801c873b04542ec80151fb10a4608a805d05210e6628b8267223e4e5a148c115043e176400a801b01c60a4414a801d037e) (ReplayFast.packedGroup 6 0x37c09b805d04fe0bcc0728c811c7615bc03e86e52d8205da072c1d3026a0d641928055061209fc00a83d103ba036c85795ce81bf301c5bb8bc707a2077202ac359026a04b4179805526b230345d28bb5178e15ac97a405586b20c4413f8135021e015469a8d111a7615acae780d183a604cc2e08b3501ca037c0c14055825a071c1ac831104fe04d402a8d791a961b942b5894680ab04b409b835906220854155817f02a20c7c0e381d301de0bcc18a81ad0e4e03443c2878f0b820b5416c82d720ba150c02a81f286b304d409681d32a120c2c377812306b2352c5e38c551a2205e409b806302a90d6637781d30616048ca84805d06b22e945bb8bb50556018c03e8f5e86b31bbc0e9830b0246542409b835901b630bcbca8c428247048c06f91da86b3542402e801500c615bc03e83591ed604cc726835da49a076209ac12d002a04d46dc8c0b026e0d74a84805d02f20d64642435d802a302c6bb82f31c7a09fc17a8d39061201743b88c8485eb04dc0a8864d05565c5c18a4135825a005409a950900ba0c2c0bc82f506ba018c03e83591e6e469415f8f6f2a8a3d7a1aec01501de30ac5b98a0d202231821acc06306b10bd66a38bc31b0a40446864179aa120c2c0e9801502663ac42e08b3501b606fc06f9041206e11bc9af938127e504d6096801502f2085418482f5026a12dc1ae8d372a0a35d21aec137038e0d5c92d8cfa86af1a6442b937e85eb4acc5d84135802a0bcc6f480151aa6071c00a80ef026a34620bcc27f05ea05e41ab42f5821e005460183d105e905e602e827f021e074c00a813702f203841e885c118fa36c41fb8e3686af00546c280a1166e03a463042f5862200541798b7309aa30245e18bdf0f1a1b7cb9a832b26ca2fd20bcc01505e604dc25b8179187e35d46a3807d04d315c47bf4179826e071c188801505e61a649bf87390e7a1cac42a934b1b6e320c3c6826906560b8c1728e2c825b043c00a82f302f204b45a98b5b165e2afc58784b70d320bd45ac90510c5a4d2c184885123e220f42b8867485eb1a6400a82f306160f4457d8b3b0d8e0cec005879710e21ef44798b4e825b05e408782f3025a5424185835100c60d5c5ab8ac305ea5e5c43880930016050483242f5aa1201741e88aff162615bc03186ef0f261e543c4876d105e5eec3598b4b15d60e4417a959086af15bc031835715e22cb40988b0305560f44a888b250f2a1734936435780c616ec947882910561e3c4138b090b761b840e996c900160d8cb698357096e0d721b1cb0d10e22c2a1abc6992da60cec248949315790d465668ad9158e2aa41b18ac8825b05e408781d306a20c2413f8af90dea4684096856b15820fac5ae412d85e6102c5ae8b1315fe1b94326812d0f261e2441e952f2f7619c40f68b4b0c46093c1e8808706ae0394b07412d95fe193437282f32f2e04b43c2883912b219c45a5947b2c7d04b65898aff05562b0c16b82572f2e2344179952f2f7648140f68b4b029e093caee947b10b225ac09180930259102e18b8ac107d72bf45888363896e0aac93196d2862f16ec370862d06c6575c2f786bb062d0d8e31686c10d7a51ac4944351821e074c00a805d0b1e0d445968b5515a62d5c5a485bb236226b4a7d435182f2074c37a83d1002a077456c8ad7159e0d8c56486e10c5a15ac2e685ef0d320c5e99886a683bb0c4400a858f00ba15bc5d582e305ca0cac0cd94fb03ba0b364ab8da50b524bf40e141dd81422fc20cdc8f7109d05e60878015163e2c8c58a8b1d0dc216ec558923b16021a64b69884b10a61e3c417833b15de0c241858acb07a240cc9d98b16821f00540bc896509b60bcc0cd83170396043c09b97632cba12b49c980a1059a37aa087c2f302f2066c18b835102fe043c26d81d3002a2d2402e830920a2528c5ae81dd15fd043e00a8965016e043ca6d92f8821f259426d810f27264be21a8c2f306a1043e26d810f1fc641b2087c1cb059a043c49b435186a22c44bb38b1286a3072c00a8965026e5d8cb2e8d791aee12b405082cc862f066c00a817912ca0bcc18b8bb517622abc5d9831926e6588a18cc62d0a110c5e0bc827f002a259409883172c4620044138319181a4e94184805d0ee22dda18cc4ab2f565b4c6044317802a2b0c3b28abe833705e4179819b15622f1c5e29703176d066e0bc819b1602352c1f28d48833705e40cd830909b6528c7ac419b82f2074c02e817f0396136c5a480b7033604dc0c793191002528cb128dba8337528c591417982f2066c5918b010483528c558419baa12017426d81d3002a066c6dc8bc71a961ba409b817f1692362405b88608337073c26d801503362f0c5d38699176e3e2cbaa419baa120054a518c311a8e018c9818d3c82f30c2ca84805d09b6074c179817903362d2426d8015016e41b41208d391aee24e46054241aec62dcc5d8807d275d066e00a8abf16b6528c587417986160bcc12084db0dd205e43cb880727364cecb524179aa12136c387856f00c60c5c5568ac3155e05e415586990f160c64403819b2d510c5e0e58abb0d7a0c5ca51833b15fd0c5e5899303160505e6a84805d03a62ab45618aaf05561a6418b97bb0632095c55c817911ea51b466442418dd20c2c26d82f3039e588c40187ff10021cac3af878f2632209c1a880630ade400c03e885f20f2))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac31684912cba2dda0b5c5b502d504b63798185025a0f3c0b5c771272104b605083d7192a1c2424884bd21a211bc6238c1318625c5462640db815a05cc473916b008604b4a1080db001a05acaf2850506dd05ce0568173277a4f9a0b9c043025a508406d816ba752010c025818522bd04b606d80ad0086012c023800d066606cc096811f0b1e10ac00e412d8dae1b3436985f905de258c0f841258a5e222206dc0ad0086092c12a80db0742153408a9637257e047a091cdb914d20a6c65d40db80860954056824b03f6011c00780db06864fca06dc04704ea010c12a824b0a9a02b42c180db0b56242a06dc043015a011c12581fb0b3902b606d93a901b602b4021804b001a1bd40498123033a3c542fd80b904265a0ca2c412381b6024c025804704ea1c2425e83f10361036e056812d024a5a240b580130bce010c091804b008e00ac00792370de6036c87a85c51a62024c1eb81730a32012c021818482e702846ac824f12de155c9f388bd078e261c1fc909705ce093c10a893d1fa225bc13b9686824b011c025812d0246024c20a8043015a05ac127819d02660854521845b02e611a4a0a812509d905ce89a8f43226e089c7ea416b824602b408a8133048a3fec09683430096048c0568115033a011c2ce412d82460c3c0564123815a010c023800d049609542a68213260202b40218255022a0f82073c52d239d02b602180470022003409780ad2752048c073827504ae0abc049816b0dde575419381b30e1e05cc0bb89ed025a109421e950282ef095c0bb815102f25d8c50d80f3187905e662180f3144105de6148c2f0e92307a0b9c70f184e0bdc6178c1f0e922d820b5d3a90aaa2574387932d22a65d44bb18c2e81cf0034056812f0096010c09180e702ab155401140e7a7525754a7a826f036a219400e828f154a303c562845302a20bdc78040ad8096039c0ce85ff0096039c0ce83110cd2024c05085c50de6179c87a80470056004c007800d043e43341058443136214f405688bd1bfe0d147e8412d96e22db47a58b7681cf011c188809300c604b4192827502660bcc021804b0026003c006812f02aa06141248b970d121b74302849d087a50c41ed8f5501cd05566108a0f18622d94565813582a203ca096c04704ea003c09694312fd6229c188412d801a07a4023804b001e445c0d84123914a508208fc6ef023e3f22056c6570af2088a04bc097015901ae091806b1e1d048e09185ff1d21048e7b0826f1e9e0282087c6dd268e3d5c3464103882a040c88940e98b7605aa072c62d0419037e08a854481bb1bcc46e92290aa21de206dc6f3022a428c30240d198a22b2c62a8b65186259040e3817680ab043c0e98015025a04d402a80d12a12017418586ef0246036c06e8063169226b424d81af01be16ec6c140dda14e152206dc0d106161bbc0e981232a12017402a8135002a05e41e880db0ab6037407285eb01d20e3487a819d175e561c1d194cd27da4bcc43f83d281d31bbc33e819b2be5039637780590cfa47840cd90e9234656440d785bb11a5037606d855b01a205e418586ef03a6048ca84805d002a0bcc031846f1d12462c8e692890c4626b42ba82bf21d1036e068950907a205e418586ef03a6048c02a8135025a036c03180590d0a443a06dc0db1846028480e81551865036e37085bb01b61f942598c2111662d9206dc0db16d22dac238887116dd036e0e3813702ee30d461b93e310e230ea068c055026a04b408781d3002a0bcc13f80e501a2036c06e86f507a207740a4831701d22dd20a4c56b09aa03a662081c7026e05da06ec05d002a0bcc5a489ad01ba15ac2b78c7e81bb16eca7d831718fd036e06880e504fe04b408780db002a317c59b80a101d1036e06880e504fe04d409681d3002a1bd41e88131166e02840ee813701b641a2068c0e504fe015409a812d021e074c179830901ba1bd40688123029215ac18b80a1221d0526087812d026a015413f80e501ba0c2437a82f302e605245d18bb30b761a642188bed03060f445f041838d321b842e6948f17ee51ec5ff949b09fe1e5a0b9c10f025a04d402a827f01ca037406883090dc20bcc0e3813702e633f44ba81511aaa16ec25b94991ac6204400a84bd216a43d42168baf2b0e0e8c4d04173826e071c34c81771a360ceca5d817282ef1b842dd93f682e704dc18a40dd86120bcc06e8d33180a05440e381371ae21a6419d87930e561dfc84386230f41037618482f30632210c39e872f080e0c24179960702e602dc03792ff2602501412780dd0aa2084a072c10f01ca0c2426c80e5061209fc02a8135025a00540688931038e04dc0bb862d2f4e42c431e8d5b104a16ec25b90b506ae12f46a141779a1e35246c9950481cb09fc09a80550dc204b407286f502ee361c6a48bc50b7612dc0e3940682ef0c4402e81772c822d946188c45038e12dc1ab41778c5a1b84179856d17560c5c172813105d62c9c4e381c7026e560c6bf40e5826a0154087801505e636cc93083171b05037e02e80630ade01f41ae8f6a80ab04d4096810f03a600541ac827f00aa0c94091830905ba037c237813718aa036c85790ac80ab0d6413f8135021e074c00a832500aa0c2402e80e51b6a36ec62a83d10ada2eac6c482e305ca066c16694fa81cb04b40e9810f026a0d6419280550612) (ReplayFast.packedGroup 6 0x544ee80a103e62cb403981d715c203540fa820b2a0e2b3420883cf05a604c45928af11a9a269a105c1f503e62cb45998015166218b410594d32341082e050809108223dba0fac1f3165a075c0508b1523c2529c00a83cf03ea1a1491441f5ab222bb446a85512b7107ce00a89dd03a22ccc09894db29821ffc400878f26322c0c48f951105864dfa0b5c09102d507c6186812d835a004c050812d23e64a644678ded1392471a096c0a1025a54e429c8b1a825b06b4050812d2532233c12a889b18c504b60508255113604b20eecc67167d06f630596d8835b0c34050868f0a7254e494e800d2ca61bbc34882490046426c5f88f8482e704cc12783db2a4a561c9e0906e826700544128816802714dc009929d002200341a5830d1e66028433191e10dea2fc45cb88e900b1004e7998537258e4a74006813312da004c36586cd0c02561ca0883e1066e106c1b74013826614dc963830d1e660284009821502e603bc13788e082e702841f08191214619a41cd90bd093d004e0998537253a003418681730322004c851412d846e2b32009cf33061a0284096830d0a6e4a74006813312da05cc1f0839b1172188c00985b5092a09246e4846f0d2a284462f8c6503a20d54257813082e70f5c00a80e102e650241248f3e82e700540508b37238504ce29b834b026505ae2088f66826702847ad412d97e2198a092c3bf050a0f5a06dc5bb03e9011e02a802280870f1c0c240379402300c3558b88806b3d8c2348f36805700ac023803504ea036c056804b001e04941a18043042a00da021c12d0086024a096c0db024a0d0c0158047006a09d4056804b001e00de2c7832327e617648b680370771010e06d8125068600ac0238035015a010c025800f001a09140968bfd1f760f1c097c7cd27e504b620a80ad0096490a092c0ad0096010c0498415024900de0b58020806b00ac01a80db0096067409680ad0086011c00785ff2b2200dc1e7855f1c6a43c48d5891d1fea234a01bd591099200da096c0ad0086012c20a85ff024b56443b8924281b700d4015804b01b63ad40ce40db806a012c023801304ea036c13381250dde42fa092c0db043e00ac006830f061604cc0f4948307b5036e01580db008e09d4007817927e5036e023827504ae00ac056804300960034ac8830b061e04cc105846f28e100d601580ad0096011c01a9543030500d6015803500960674aa18043015a012c34295910cd2011c00780db286622f42af837b079e3e2a06dc6852b22198a01ac02b009600d4842819c806b00ac056804b008e4cd40c1402b824a010c015824b008e00d4008800f055e0ad40fd80da824b010c0158047006a09d400781250b56436c9f94125808600ac12a824b0a9a00d4023800f001a049410993f3023e0d0a092c047006a010c01582550496153413a80ad0026099c092823102b1049648486ef0b06220a015c047006a09d4021800d0056226c10c93ef229a07a408f82910b1d00ae0238035015a012c092802b1dba34aa015c04b015a00ac02180111ad604bc09682b50c2a0b1ca2e412d8056010c0258185025a41f4473412d808602b4015804b1ad61554092c02b015a010c0259591001a0044023804b008602b401a802b024a34ac08f8f84824b09d436686d30d16574c7a28d2b1f0a009c14481f08057011c01a82750086012c006802b229a00749e9402b808e00d413a80ad0086012c0158011001a06b42c7935f10ee0ad40ac86811146422c66581250d42008420a843d0046119c0968172835b10a400e4125a4ee2ff42c8854b1ead00d60258043006a06b409285ff16a2195c0de80532a2d06f60d6804b008602b401a85ff218a2ff4297850f043231442ad8c4f16ca16d42f88833100e530462a41ad808603b401a8053015a16dc0d6928502b106b6021852f01da51a42db8047035a57fcaf29472835b010c29780ed28d2092c71c952500a6003420640358096010c0569591006904be8708f3706f243b201ac00f0056011c0258043015a06b444d8255188a02b40258047006a50cc9bc82c71fea110c85488f0806b012c05680430056004c008800f025e22f42d2855f076e0f0487488b5058e0ae4941874d255e00d47b78f5f0a6a11e496886fc806b00d48cf95b5234d00d6a0a8415006a474423c88dd2b3900d6ada8081236611e401a959c835b226c7b0919121be46646b5873711a61d3483992af117a157c7569192830700841dc41798b5616bc4534177837a0b048a74173a1c243bc292833f11a61e7c86e910d21cd05ae12988a882b309644828fad21e104b64698faa81db045412a40dd856a036e28593f2815b036c05680430096011c007800d06120c2c09980dd033a48042c7832501da4fcca188c1b03e25fac552957928ee11bc316918f0fde18aa076c0db008e012c06e8323064a067405681330022003c1ed8fbd01d6520c171812d0385037606d80ad06160c24021804b008e00ac008800f0bce037413a9149245217f40718af327e609dc03981590a1a1d9c0764159a29245b419186f305ca0a1c36e88e3025b272c242847d028d03b68af96872c25037606d80ad01261bcc099830b0612010c02580470026003c006812f0b6a17fc2fd80dd025a22f40ac83cf03ae01cc07687051de1056605082f302d639243f7877107264d5c446815910ce)) (q (ReplayFast.packedGroup 6 0x38d425e818b21a10b0e04891e50ee2500450740b584e609bc2e2801b22b602d40158984806b00d402a83e0851f27b450d84af144100d601a828f058646e410f83108587015487a8035253a0034008828f07920d2c300819106164422147c05521ea00d494e8011069618040c885c5051e006c23782c321460c4481692d113090b0e30080550322171487a801b05e616d4161403580aa0a3c01a80910ee100d630080550322171487a801b05e616d401a82c3933a1b7434a82de806b015401a82c3012218040c8828f0b6a428c18882e311824e42171c2dd05e100d6048922f06321054050841100690b7e8c4915f0e1e15241a283192762236435a8b768587015400d90f50322171430082070d2a124417985b52312457c387879911b20d1403c866f27622dda147c5ff0b4108363ab863f2305019e6be8067041a082c535420d83fa0b0c207820d1b9a019c0eb828f08ae541c6e742c380ce075c1068dcd051e4af4a838d131b9e1c440fe4067841a0f846e581fd039e08346e6828f0142019ca8485cf13be373a106c01514d607f40e68079051e02841068dcb0ffa534c1e782f31a2636f4a24941b261d0836379828f002a29ac0fe81cd00f2045405084db07b2083440287210202035478a840e841b0054535820d1ba10a3e62c8d7d051e01f40fe428f8142118a055c0ab01660f3210bcedd0045081e816927d0db907ce898928927ce081c9674197a8d209520cac1951eea3dea0cac37506f2479a029c11500a50606885839882c310249d482e281ff4994017922f042d00be19f80050e1212441e7892d005e0054048807306160bcc07f819502c231940fe8c331846541409841618e12124419f83cf00e605840c04195800a0f3c7248f2723c23ba20c0c33f002a094c0c080bf2709060619f8015144227b450595051419058619f801500e60f3c38480ff012212f4932809303e63efc1298f29067e005407b91691442285450586c7141903fe2488a0f15962d94b208917123630846238c13188a071c05f831f02a2035c0c085d10cde065c0a68c4d00e201d439a873b0e7a05f40bd84bd0f921c8442a86f70126312462a83bd01fe20547e1863305be1ab2017c02f0bfe001413a402f86161bac017807303ae0a3c33f8179079e06542fe861702c24a6a147c02f002a02440eb825706161bac1e7826f22924c1c00b8a0906da0e440c29470805f087c01785ff02f206542bf86850cfe1bac00285fd061a22dc2a4956d0586044a017c26f000a017437593070c0a00bcafb828f24ca024c91784c91e550d1662f8b7114362b4c18c86b4867f321419f8a1d068a31f46308b732cb22b521a2cb7315aa0d1409b8c3f190a075c19f8a1d0392524c2489505296618bc6154345826e321419f8a1d0392089c5cd82250dbe18b4bd3958318f60d3c63a433f867e0d145b98c8523e230fca8283e518563064113434596e63214257833f841631f219ed64900450cee18c80a085d70bac3478226867309cc5a44337839e4eac98d846c866712dc5c342c788ca03f2144d48129a909fe210827f058e0a220eec91922f6077209ec1d72752397c09e950700ba0c2c10589e1066e018c19c800b026e0cca19cc339067a01ec2b78f63061a3daa19bca1706a10cce09e81d72a0e002c50b806300ba3d9c03e8bba827b397c9d4813d001604dc69f935917de2eb431685bb0d3205c43538b9910a20c2441e8925142d04f672f93a905e6050409e8aaf15862b04b1f817109622ab44288309107a2aa42b686748637072405f80da863359841fe43178dc60eeca674315907a0632177cd6f047608bc7a442ebabfa008a173c90511210b8e19483e085bf0ddcb0041bb8376120a16cc031128900fe01f8372804b00941fd42d789fa144a166c05511a90b0e28282e683bf077c16f42bb8c3a226a132c01527d506062508180843b0874132422184424c7a147c1e509390a2615e82c920750a16165922084ff42c48fe82bb084102c69e080b12905099e0e384b7026e0d5a129c9d3017e2aa2113c22718fe094c1058a1e84a703bc5ba8ad7190e089c63f81d722ce094c64194a718c60bcc12cc4b70cdd094e1138c7f0bce03e2113cb752956321a111c4ab2ea90526371838081f34ea4021c323064a01540488043044e590411180f9139e12440a484eb0e1d088e56b813716e903e602182592c82089c9ff805501220bcc4e7814913a62b645548ac901ee03e4b2b93d4829304dc70c404380aa094c02181490445096602a8258844f089c9ff42598b1e02447b391c30446089e133813709a9010e02a825300861c3c113916680870c8c2c780550e12470c8568091015a0f6c8f9888100860344050425380aa02442c78fa504a6052613380552182135411281c704b2052450f426795ae15ac565414989aa072402a825918a6052459b425989aa15ac31683e52ef24984315834f1899094e02a80910b1e0bcc641892b125e2b5450e8c510c0e1c9c394872f1f4a1e3c98c88430ac2159c8608c3f29ca1354b65962f027e191c16f42498f5200ac544422780aa0bcc1138a1b0fa218b4510422780f2313c18d87d084472b5450e807918a10836371950c83fb2c0c599816b09c507ceac8834917e105ae9d481d703e602840b59507261507ce0f983d10dea01540fe420b8dea07d602a93a083e7) (q (ReplayFast.packedGroup 6 0xa6c64d40cb93563e32027c2cf02c100a6006811a801701549d086cb032e034400581d3034e03841058029002a06b4082849b019a032c21182551a420cfc387863902aa2664bb086b92262049c0c2804e835b074c10580291691065e00580550ca5060624d81331eb5002e00580d180aa5752005c0150b1e00a40d681970a6206040f5820b03a603840148b4909360344014800b06be18e20c0c029035a065c29893a10d9a1b240e980e1041606f45a4849b08a2126c01481ad01c2082cb768477030209920dec029032e14c40e980e104162d2424d844c835b04cca0241978052005402a8196834f082c01481d30671013e014804f28f906963368226833b16ec098419b84360ad20adc1fd026e04c2070c05501c1044e9fd81dc81d30bbca7d40e180520c3412a8023113603840d6868f06323fa494c82c481c307c4014830d04aa005444d833f0046082c1eb80e125fe074c38780f1264e03a48ea410d8ad615bc1134109a42a1ecc1414107a8be255c81740ab8b764712043c95724dd0216299854d073d018612a8226805301840848275002a16dc1198029020e0434006895504fd018602e950904de00a402e80870212041c086832900aa4ea40fa86cb0d9a220458d80a100c214ec27691612f5e066a030c05d020e0434043888107ae00a494e84f909fa01847d092d30d7255440554061a3b609fa014c1a503c2078c03083e30c7a10540ce931300ba0214043821502124ea49d086c90052051c08985e1092623b2014c107021a06940f09313033a01840f1895507c618f49d4802880c30f8c31e843508860674989805d010a021c0848107021a0ca400a97d104ea06940f081a7274213143648189091e4c4403081e70166056c28c833d2be62bb20d3c1a503c24ea20d2c32900aa19e20cec05d2a120054412419b89920362014c3d700ba0214043819b072a531c014419b8212064e1f88274831f0acc69182ae8317510444b400183261134000417da1f60af489c416d857241da0a2c57d0cf61a0409981e5202a0f5209ed03920d6419c939905e82671a1407ac5310aa20e7a078c02b1101034e01e903e806f12ac25b8036817b3c44050402d802a00b205ad34f004f0c3400e400182660004005820d008e02d409e802717ca054cae388030e5611ac5b595c70ffe1da4374800b017a2e64b1c8bba804f0004005820d026602d409e8093026e009a05ed2bd1f8e103c0f685cf0536211a013c0470dd2002c01382f3061e134c0698c68804f009c00595c710062004402872b26321c8405e83e718d2054c0b791c9126a31c205ec1a5035205bc078818e804f002c013840f257a109cae3880310021cac98c816f20ca03dc0c7817f02d9009e10a907f0dd2002c33483210b9e0a6c06a80bd0ede20cc4239333004e17cc1b284270b32146c2a0814501ea21ec0be817f04c615dc9538762828b0bdc692402785a60a6c2e7884703da009c9ec85832ca504f6049800b008e2fa409b813d20fe4e5417b8c6b1a4e4af42078e430b9e0e240498be9001604dc09e907f272a31ac17b8d27257a103c06a83211c16054c3b7814502fe357a05ac09302660004005820d008e02d45f48137027a41fc9ca82f718d6349c8b592bd1b3207b42078e4300f259aa09ec137061e034c63540b582660004005820d008e024c05a8bad17de1a641118066816b002c09e8d65008e1ba40bf80b4827b5304401872b027a528c0b6ccf3026e0bdc0a8816d20fe0c3c61b41338002011c54289fb02662a2a09ec30b277904ce25786e900160cdc5264001800204f40334001a7520c3c049804700022a2c50a806302650006185830f05e6024c005804701a631c40008133801a41ac2dd806681a7018c06940478172032419f8047150e018c5a18e5f0126034e03b91dc811305fc18e830700ee1b7c0e4864b02a64fa43a292ef038a022439385710ac615a431280d301ae1e3c0d3832d0b3650b2064c0b917d65d1470e8e152946358205cc8130c7a024c72f90b0808f011c5a19395060a0cfca848e1a816b032403340358da60f2c99e8ec2801b0c8c01a80b5022a02e418783d7002a003487e8309005643d41a58881078e061428c40b9801a00ac05a8015079e01cc0eb904c801b00d418780350612066c05a85fb0c0204cc2e290f5002a006c01a90a3001a075c38484bd031602e47999091089a0e3ca3a418b897a062c7f8945883373c5405a400d816a18042fd803503363ccc38980b9001a51640cd80b50bf61c4c00892d10c0244220cdc0b50c0217ec85181330b8a43d400a801b08a2113426283ff121a1bf44c2417383fe520a099c035061202d48548f7881a3132401c405180a2087205ac05507c2510c01a819d1e660c3405a87f1026502d60ce8f33006a0c34127929d001a09bc1ed93c12b0e48940b94035806a081c3768055012202d487a819d2702213c0cd92bf0696004c94e90010b464e1c32c800d0022153c7e2860b037a3c5c06841bd802202440de4207840e02d40ce8fdb0e1200d2114d039046a41a2103c207006a1bd418880b50b1e0154048819b05ca0b8478b8042840f08a405ac0350e1217ec46280350b8a02d41888eb5072e12f444340b5806a0f3c02a801b03ae43d437885c50bf6081c96288c504e6024403985e7061657b4851836912fe02d41618eed17e2) (ReplayFast.packedGroup 6 0x15e19087690fd20a0c3d981b700ae11543ae8139022e1c0a084c1cd02021c7c38d872b0ed21f249f48108824f073407e83cf00e602349d4830b05e60054005809100d601dc080871f0e361cac3b4812308de07b4195828327d24d94659412380060c341a18f6d1ec60ecc1d28f0b262e3d9207ec0fd002a457c091812706022c8a093c30104822c72091c301160103f604b830b002a01ac005809101fa3f247b08249118641fc09b84c1164503f600a809100d6313c531938b1639025e00a800b01fa313c5318db3163a01dc04b871f0e5646dc45640fd802a03f45e2800b13ea074403588c3024e2ac207ec12301fa01ac0fe8317164503f60918015025a089c03b80fd0e3e1cac46d40fd80d603f46c3412d8246072c00a806b024e01dc9294127ac4a201439082888247002c77c405580d6002c02a88c3261e2ee202ac06b00aa03f2082c015141e01ac001938d08de0fd4513409780d62f0407e8d8280ab01ac04b8b1700ee311a00ac11b0e1212449d482f3022a534c00193fd0bae396c02a801500d604146ad8931017e2e1c4218855011a0d840bf8d4b2d5e352208dc015022a1bcc00183d881df000ca9040558dd6045400180152a0e075c1ec401181de4ea4008804702362f0c02a830b14ca07dc6dc8d472eae343208dc0110c7a36e40238b1f01263b92008c00b00220f8207cc00b07c1004607c8dab178636140088db881f3591c077c0f901de0f8207cc00b14c903ae86182fb05f903860018015012204549d488aa819b175c9fe4097817e513a008d3a905e62c7c25b820b14ca075cbd3866f1b6e01dca83833e8007180400680110bae000c04b88f90799025e300800d0b4a005400d86730022175c85180cd012e3ccc1e785ff00064b6c84886cf22c2347c0ee9246819b004403585a5001a005400d8673079e18042ff85d72146233c6dd8a671b66361c18b8bc4812f003407680150122003404b85a50bfe000c00a801b0ce6061410b40978b4a004430085ff0bae000c00a801b001a14dc9938713025a226c0078319012e19cc7938227004624847f4940d04a60304816807922f9025e03585c7001a0d2c2ff80ed046e226c565408d81aa035c6574011801a0cd2001c5ff011a000c00693e70499000e02e86010bf600342e3826f26e2007494e8003002223a2046c0e10bfe023406692cf012d0236006808c81c3017430085fb002a006c00685c70b8a425c0f9916b003a4fb400180250c1503362ab832b0bae005400d86011389025e006824d04de3a12009c00d2751000e005800d248209fc00191e107c1000e2ff800d1e66004c44d82550632000c13f95db012d000e30085fb002a006c0068003214502e615b8f9f1ae50216341843f0a72237445f967f0a2d01ae00580b90bce0334070806b22be00bc042406b80d603e4075811a80d7018c0358a67052e32e208dc06b204d03e60358b7d052e27d2075c6df01f2046c4ed8a49038e5e9c48a80ea82371b7c07c806b052e072456f8c9b2f4e245465a9647081d03e6031806b1df20a5c65c8adf196e2df41f28cba81c303349d4915f00c6085a042c0cd141e315461882272c822d940e4806d86760d5a035c0b9019a024400d807300d6003472d832322be0df410f831104da01b41438cc880db176410f94892576238c0789377010a0b94036804d03124cda035c0b9019a01cc04894a7036a4e5c136826f1cb60c348af80631dba3be403580f7165502e605c80cd01c2283c08d8123044e03e43728c4f186208245b2412386164ea48af411b819a03845078c3118422d945658f8502a20342070c0cd00c6046c188811b01720a74070411b81720a744fa8a692752298ca518a488173033462880631a8e36e46db86df18a229944c48bc302e20724686891501722c7c04497a71b4651846d5410f827e0282070c30b1492299453386e513b6038477c8a6913ea18b434c97a7147a03ae530964714b903860bf89f4819b0334070830f022a05d2070c0cd0de6045400d9689246e0034a5381b301c200342e285c705d2080c69440e1819a045491b800d27521462066c11b01c203ac0668931038e048c6a48d4719de2924372864d021e0544bcc97a71a82591c6a141239262071c9d482f3020a03440a88d0f1a1a344437289152f4e3414b238d08819b046c07080eb019a048a08dc0e101d60334ba2812714c5038606692bd06124ea407040eb819a582c58e92bd2e8a03aa068c13701e5033606684db07bd0336066918501a2046cba28a63163a049e8db8d0b1a8a2f040a882f701e5046e06880cd230a4f0412b80eb0236048e5318d0b1a8a36cc3df8bc082374ea449882f3020a04dc08d8d0f026a352208dc13727520bcc08780a11be602fc25b81991a8d043e68887bf1a9503ae77e823e81a303444ed8b0103a22ac41c18b2281a303349e08257290607b48c280d1147229240a882f705560b543c389f514d21e44a1640d1819a461426d8519019a461406893c102e6178c075830f0236200c3c4810f1a222e4ca518cee821f1bbc0a882f705b6043a08dc4db265e3e2c05040d19a1a351c1498bc2819b048cb05811b01c25d149d480d105e60c2409b80cd020a03cc0a88c8b0536343208dc0d129460332082ca3914ce29240b88a6881c336c4531829b196d03464fa8bc305362df2066cd471492)))) (q (q (ReplayFast.packedGroup 6 0xf496a824e807b5574109945909f2026499c403b8ab6061c04a827f0142085413b825b048600ec01e408184fe0284006830d010d00ee006803b226e1484b31874d0fb602044189258810300348bf403b8076435c040826121b102062f58080807717ac01d8fd2807b09fc006814b007a17ac82b859904c202063b18773054100f6797904b21424164b39880e805f00c4186803d0062020402e849b04da099c192802e80a316ec1c6402f81420034035966900a2163c07c813500c600bc9e085bb0579014609985fd22b900f6018849b011a04cc136826f274e3eeca9e88a106e221dc2c7813b01722612018c00d0102028405292b7011a017424d826d04de00f40c2827f030e01240cf92c70146367427c8087219256bc2f5833f272e083c1658030807b09b424d805d01022284898803d00633ca4822905720a642b4018827900a100f6052826d114244c4006808101424adc046805d04de00f413f8049033e507ca238433010e02ec1d882cb226d02ee96785eb067e0014188403d914244c40508d21007a39e472c9283024a1d3494984e1010e0de426b9156814b01ac040c05d0936099c05290e9030202ec05f8bf1001a1a5c08c92830ea61e9c1798f5b0102188c1c38b650aea05047c08912817f02948748181093602ec02e826d01d202fc04040e980ba5642040c00d0d2e3d6c8d1862301d23c7c827808120d103a6a0a8415142e3d9c3e5914a8177003487481810d2e0294046849b04da01240cf80bb017e507c21990652cc61d348e3914b238a45cc8e18331237902fe45091308177060402e808d0092067c87480a509362fc45b2906522aa4e24871813709e50296874826f0936017405f81330ee1023602e849b04de023405d80a4817f455411a80be81771dc46648133017607a205fc0bf2712207c02c40a5811a126c05291c1001a09ac09e831920390296046849b04da003413f81870092029408180e9063204c462c810b0872122462e84990e12317a085d1c521d241948b991c70b3200ec351878081d34704046c49b011a3f04046805d026654a47d1926900d60de4918408d814201740068319021604cc07483af07523cf413f808d12ad042e050831900ba1c240ee849b08a2112c975830d1d11023611d822f1e810216085833e8017002c04640458016011200dc01b010900060058000830f002c0c34037801600da106c00b04190a3e005828e85df002c8b442ed80161072174c00b05d90b96005841685c7002c1b342e1801643f204cc01b01310646005819085bf002c8bc42db8016303a16ac00b18f10b4e005912485a3002c60842c580160daa161c00b21210afe0058ac4857b002c55242b78016114a159c00b08210aa60058c1a8527006c95c428980364832141c01b136109fe005838a84e7002c64a426f8016411a134c00b25b5099e0059598819f002c06742658016279a131c00b1449022e005808a84b3002c4f642538016294a120c00b14a908fe0058a508467002c52b42218016293a10ec00b13b1086e0058a2e842f002c4f7420b8016288a104c00b146d081e0058a288407002c51841ff801627aa0fbc00b153d07d60058a6883e7002c54841ed80162a3a0f5c00b1539079e00589d283cb002c51641e3801627520e9c00b1469072e00589e4837b002c4f141b78016275a0dac00b13d106b60058a20834f002c523419980162a9a0cbc00b1405065600589f28313002c4e84175801627c20b9c00b140905ae0058a0082c3002c5224157801628ca0aac00b13f904fe00589f88273002c503413580160f6a096c00b1541049e0058a9680e73b0415f80728247002c1ee4117849e1544837401b8016006a084c8b100cd04160018f188203000c3f5409180165d1404840ff8a6251a207ec0150021035e2f3809301fd02fe8a791550596088203ac003278e0fba039c19523be47641bb8f7280af015c9d4830b05e601cc1e794d300aa179c00580a1017e089c18c80d7141a27b403a8a2081af0c64b5e866f16c62db45af919b0fc20d3c5b540bf85e603f406b81cd052e0d4c05f825901f757b45c240bf971e02fc09b8607283603ea07ec2f3001603f451b8aa7089e57b454940fd801602344f78a05089e57b44fe408d826e12dc03a826914a901d60e3813706ae1abca5981530552055c5484057a7520c2c179800b29a60f3c02a805715023714704825917c1015e9d482f300160f3c02b8a130ae22a0c4fc862d2ccd015e9d482f300e60f3c23180a100ae0a5c5b483190cdd015e666825917010156005806b002a03f41e7807327520bcc185805514b6311c6ca8b17011a073403b81010e3e1cac9f48e611b1a362ca308bb91b2e5e9c6c7405581fa4ea4179807300160054035805502d6104452c8cad039a4c3c38f871b0e561f249f492152d7235fa02ac0fd27520c2c005801500aa276c59080571646230c91d8b010c5a1b7c05f839c80af01cc56f800b002a02441e7806b0246002c4ed8015159601ac591846f15620ccc0f6876f0505015607e93a9061600540058091079e1bc4035805500ae048c534810513ea29243b784b70e7a11b202bd3a90616299c00a8a691186099c524405581fa4ea418582f300e60f3c00a806b05a202340e681271236245c1138c13021201c403a80550e361f2490a9439070a015a02ac01500a9) (q (ReplayFast.packedGroup 6 0x99cae9400b801e002c14b800100622e3c5c6862d0dbe0c0c5558b7b00ee07340b881c501f62de2018c00f00160a5c000803115d232a418080d102a2054c64b95ed19b100c6005800f052e0c0c0188aeb19561efc0688c9902a657b466d4031806200e4007403f8d624d2a01cc6df0c5a0c0c14b85e700025d9c01c879710862154b17925d0cea5abc0c587d30c8a19243238569040a12dc251840f007e44c403194dd19b900fe650893f03be50b201cc2970e7a1cbc46d810f15b9002e0078001008e002c0e9830300720822005c001001600fc00581ff000200c4007800b0332011c035885f0e56200c02883cf2c4a04b2028c06b001e01f4018805707ad002e00780470062000402881b5060204dc03681f31fbe07dc1e793a906220284035807d001501b60da81c7026e090403182d3296a57b40b04051801e011c181862d0dbe01440368137038e560c1108357096e0282036c62d001e0c0c36f821d037a192cb4c869906421e3c090827d28590146028821d02e257b40db4051808e000402880639f224ea2028c1c7026e0f9411f82e306ad011e018800102e6062409c804702d60b14bd54047842e04e40008173032a05c40ba869903120c841e7813f0ba2011caf68154808f1b7c32583151d7500c600782bd0062011c10b8299032d011e00082a90dbe18b418180390532094c34c817f04ca0f94bd38137038e28f40f581272b06011c1a781ec8073098c34c817f03c61b7c31683e52f4e04dc0e38a3d0406086cac1840f069e0792018c00105521b7c14e8297213207244a18ca7122a011c57383e52f4e02249ad8cdf069e335a007c00f0062003c0009153155200e45b882ef00ad00e60008227060a03945bb400f8002089c01c93a9001e014431680630dbe2b4c4ae8305026e560ca3c8c7280c7000411383e528450146000822715b206b48ea8c430f7e0344617815328f231da01cc00106220bcc01c8ad9035a310c09b80f302a657b463b4039801e0bcc00082270c5a1b7c01c8ac907ca5e9c09b9583187a30ec112834f187100e600082270dbe18b40078039026e079c19d80af112500e6000822700da003e0e381c903cd0006007800100c600e402893a9057a0adca5182d080a3003c0008063057e0c2c16d815105e600e415e82d101a254142488709051d00e6007800100c600c619f8b5f0536096200dc0a1007213b2000c0010bc60212000c07f00620c8c33f813306161bbc00d800f114e020404294831fc2153402887e70422000438e81ba810b003c09a4081a512152ca419013052900c603f805d00360c2c00680872512096c88b80a1006213b200dc07f061601fc1a3800f00c60cfc03f800d011a020404a94830bc6020c0508319010a006c6364081801e018c046833f0dde01fc00681d7000e09d404095f2812b003c091408d8dde024c94c87a923e617749ce93b50e12520c0914087830a01aa041c2af056200642dc4081a3b60a2c152407fa752003c07c4051823e1ea40f4400f843e0014001827500fe17f402888a72862003cab6857f0006001494e81b080a300142fe8081059e1bac0e080508103000c98383ec80ff1bac00186052bee000c98386eb0c0a174c141806301ae0412028c7c5016901065918c5500ee07d201fc199034e00fc0ff813905ea08ca01fc2f9033100f614389868077107c01f80d2805f179c02a80fd0621001e133849b005e00e48ba8007274e4b1c12784fd2b4e264a003c0390936003401d81af005e0c2401e9175005e010400a8051000e093c137821309f2141431d403b805e010400a9175007a093c01c849b0076001c91f405180721622020c039007a45d4ac8400784ee09b49e0803921d202dc136849b005e085401c824f0082244c13788d3282a0e9420a812319f248ac00391710c7a02a434f40078c4622d408c92830e9a1f6ca0a841511a60ebc00682f30b32098412f8007012a027404d831d00a2419c2ba80c726ea44bc31e40519ece499c041816902ce0682020c49b00720464017821504da099c01d95a702560e1c28591bf262e1f3ca0a90d30ec2439201dc21504ce00348d490ef282a45d46838387049d00e6136802f007600e40208309007a093c6e9806a807b126c017826706120abc09989848073033c017803906460c240b288de807300bc18780cf014609b4137803d22ea00e4099863d0aa2045c9cb93c102c61b5c04384352e7500e68ba803b093600fc017830f0152028c04a80a1042a09b405b800d15e64a0c3a687510fb61dd4191830911be476c0a7807f007201449e08081010f1c24091405180a20bb4046405180a20a6c5c78087171a05c45bc4051827205cc028817102e90236046829f00a20c8406d809903fe124409b873e80a30144119409982fe053413d8510811b0a6c04380db193233b43df8aea810f0974288403995e600fc0ed8095042a02dc153968706420354046803905da021a01cc491007102365d08c0b255a2ec2043c14d02fe05ec4b98b0f0dee01c4ae1408182c6020436b86d30c420b5c1fc84c68103003412d8987048a14ea01cc4510072032203fc115246d00f6006803b019e02a401780a3093609bc191830923b601ac045803d026639e201ec0a1208601fc1d2838c807700bc24d826d04de061c0248323064a0c2418788df02ca02042ad803b013e) (ReplayFast.packedGroup 6 0x25466281fd005e081c18380811959007602e8c1d011a002c60a85bb003a471404295911825023e03f8f6a80db01b4883828520fd01ee0e98b8d19da01ec047407d80f601f401a403183a200c2047c5bb0401017e02f808e80db0d7c04c403f8cd2026a01ac09f039607fc01a81d7012a1bd40da8327061208740b881b6806b07fc04f81cb006a079c005806d012a06d41819661007d027e04f81fe806b07fc10e818903fa12dc03685bb0dc25d6c12b93c10069027e0c494a3043900fe316803e813b06748e2409583ae1bd4193830f012a000400e8095001a0004003936e812b017404e800103ae1bd41598095292600d440480b11b423d340f7815b23ba03c48f983c717f902560848094813b075c98a409b8ae2024204cd0490592450a04bc09300462734822409386be008a038d4a31555015e182929480a305e40714047848e00a42a6823106860224122805103f6011c0cd827480a3022415882450a9a08c402340419646024c6da974d1a9601c4020805d059a0c246dd8bc700a23442020c071008207d40e680971a225a1402b409780220c241858c5500fe36ec2b68fa480af010468882ab2f7648f46d38dbb031e3dda020cd4b0082015c0fa80d50022173c19081cd00e20c241878d111b76340432682ab127606ac3b58313031901c604993a91b69015e65d81f500e2010403b81cd012636d44ca8991002201ac37a81d7257a541c68883271b76340418f864d02a200345e391c5026e015c49d9581211e15742b285e9031a189c27b8ea88127136c00a4091821a0232001c00301fd004600180108053000c0144037800600da046c003067d010e00180428117000c172408980064c12042c0032701020e00192c080ff000c2c740758006162a036c00304c9019e0018ae680cb000c5ac4063800633a2030c00302ad016e0018ca680ab000c671404d80062e2a024c003181100d60018134805f000c6614027800633aa010c49b01261114010800d087a110c0c1800d028e0efc0068147015a3ac40a1811d122100862218445004207847588027001a4f940a34021826600342228443010e008422283b8804f00340c1401d803a01240138035005e0eb48da91c71ca642ec4dc91bd235e182402a804d21d101560018f67018254e407c84fb09d21b5402d808a809b076c29f851b101e16f4aba874c805f009c186802f1fd901267f48026805f55240174035861a470a013c30d004e54a40174027804e3fb2017c007008a1a3c467802d91360182013c3b52381007600991c4802f0b740414015800603e2002c0030002163a001c02d005e009c00280150006179c13a82570092005c6ae88a9020e01ac16f807905d1005e02480ef00c61bc408085d50ba6019400e801506220154024806302020f3c3788035009a007400a831117e200140018015216e0cbc0af801700320372031c049013100d6026804900c603bc0028003005e00741798027002a087c4a683d7012e2fc4a4193e71f7200d40899020809b012403180ef000a000c0178027002a002c4a683d71fc2520c9f38fb9006a0242024c30d003a04cc001800504ea095c0178027002a179c6ae88a907d22bcc005806b017a0b6413b875105d21dd403c82a2805f07f40508027000a000c2f3802f1ece46d47f690e9238a26ec29380770e1900be33290e8803b009c016802f010a4ea41eb8015003a43aa017c023004e00bc002800309d900be0178027061a012411e801506320014001804d1fd201b2026c005002a000c094868f03490126186802d004e001400a80030112255c8a0851505d500be013802d000a000c0464027809200bc01680150522002c013934f22620c345fe8054804f0124017802d004d012603f8048805f012403f8075061a01241df802d00ce001402680ad17fa00ba033c0050006064c04d8015009201d41bf8343061a0f0c09983950512027419181c30902019a04ec3230db5026e002830d0c06012409985d700061b7413a80b307e2503423f8067800a000c2238f5101b2019a03ac0050006087cab6827480934ad4002800304e900c625682c6800b0014016c01500b900160038005002a01240168049002a00c4ac8805501d6008a018c0150062002a024c015009201d400585d923d2033a03ac01504de061c05380a3272e4e9c04d86f300e9026e9d38049002a089c8f188ce802b026c00380148123044c036d02326c249aa01ac4c50e6606e42464015802a0454018401582360454077800302021bc41e785d50ba6005401a806500da024413493f28123093c1958bf080cb0a4c3444035822a005408085d300060194050806d0122061401a84ec80cb045400a81010baa0f3c03240899fd254a4044409b81c203b2032caed2b72564200ed3a9013603e402a80e1003a0194005913117f901969d480f903220a44032409b861a4ea407c809980fe0f5a04ac0a10126477201fc6df0ada00fc36086bd2d5619c201fc6df0bea20b4415883d104e00fa046cf992dc23c4a044c957204a0f141d5925e810b07c400e40818ad61b940408835108a58ec47f40818e4a1cc420281a9298900d63668034806706fc019407f80060332036c00301bd019600193fc80c7000c9e3405785fe50fa028c2f905e900ce0328032808f008c173817c8027004c01cc00301f100c60018e5a801f))) (q (ReplayFast.packedGroup 6 0xd614a8010806300148764027850e004200bc00521d1003e0028f46801300140458f1b00ca04dc02440058026002400e800f002e002400280310082086401a8158801f003c00bc009003a009c0508005006208b411780170042126c7d791f91e120c341d9942e804f00dc00480050062005c010849b03b2009c13a8235007201442e183230ae60a1c07840378012007201ac54d0069009e002803102ed005e0138133006e08b41178016806f009c09980050062016c8c5823504e1009e002803100b208b4798400d80fa0072004c027042a0024018825504960034029849b061a00140188023057200dc01d8f5f1e1a028201dc30d000a3fe48c391fb07e621a48f593c90f7500de0028894804f0024021400d800a0b9a004c007001a0134013802100120854002803100ae015401d892723f203dc02580e7006e02841d3912900d2492a01bc04d004e0084002945b006d012e002894e80770134013802100ae0014050803b076640a201dc0051c2d00de0138215009a008402b80ad000a58548fb846911ae10549cc4027809a001c004805b001a0014013813313020e3485882c1006e3eda013c00900b6003410a80050062093c00b9075009600ec43483f3004e4f2484f405b800a0164099910e809b001c0068009061a0134010805b000a47ba02dc04d004247cc004830d000a44ec186803900b60b04061903080b700e400280371ff9015600291fe8073001401c404d80120c3400295ce80970014b36403b800a3b3a004c00d001200ec01080070a42156c10a800500621d6c02a8737010e1d444b7877504ee5a1c14f85eb124e03dc8fc403b842a00c4004803b0ab614840068005009a021c4b782772be65a1a004c0310ab65bcc1278009000e0c8c0258b350c3e003413a80f11d62031202bc00510e9002619282150012001c29c855b0062426c127800d009a057488d4055800a00c48e2828124465644434404d800a263a004c00d000e00c478387370ea21be40028981071a016485885eb05823edc00482510c5a16fa021c00512e205b40114027800a00c40394017800a00c4b2f4005808600141868031004e005c021c005061a00c412a96f3049e0c94191828c804f226c00e4017800a0c3400b8026805f0abc1a682b0801f00c444d825500390016124802f000a003c099954505ba009a017c005001e04cc30a80312692093a007c005001e00ba01ac53100e900be0188005002600bc00e95d304ea086444d895b003255148a6853112164dda017c0050c2a004c01882552746332c0a28274800b00140038092800b00bc04980051eb500be0218093001a00c4026802f006a021c10a932308dd01360188f5b1fd639243f782cb055a0d040658379095100be01891c512024554114802e806b00d4a0a404381261f3c0358043000b0014184830f01120ac2021c0430fda0b2c844400180020242021c0311e4a0b2c7c940418456008a01cc9af23a100de00480a0806b241c4348e94806300d40038035059a07840188269002655e49f9948304e500d69d48014806300c4170898480630b0cae982e1058607e400e909d012500be4348fb4804f11bc00ec015012a010c9d44011806a009c008801d15d600dc0178ae915ca4ea41848030806f02540388ae4806305c456d4027806e00c401c8ced19ce08240138011003a4ea41848c990e22010201cc09519cd00c601b8027006e00bc3748011003a082465d950d00f2541c4008b8f03664c641ad813709be338474c840f1476054c66d402f806200ba01bc035006e00e434c820d009a2e241118130809b00d401b80392946080c18d8cc080730154a51804c806f00d401c809500c61b7c01b4039806a025401c81d3171a0c6c66240398dc200d401bc011003a4ea417983090c5a05c41058b79039a04dcbd389152b06324c207834f192100d65bd8263039200d46548031194a32ac02d86e50022007456e93a9060a0c2409b862d2f4e3224ac18ca3111632841a7840e806b32ac04a8b7b194a004400e830f04c6016c0e886e1095e2e7440188010e564c6456e94c3026e068c01a82f719123f24124816f13fe01bc11b403584c6545464d402f805e33b2018c02f15d600c401786e703a2004400e962510060754184893b193100c6104802f805e081c01781d300c216ecb6d8216805f00bc5c68031009a00d44018801107a209c01c85eb006e2aac31686a500ad00de01a8805105e136c01b40398c5a00e201bc037026100e655583050fa100d6b128aaa8063013426d8039013900be01794a319520f940fe402f83a205244008827005e00c4b2c8ae8806316ec25788ca805f018c1f280668023085400580350022025401880270102339c01791ed171d00c610a802f002200c403385bb012a00e410a800b238900c610a800b0022025401c803500ee02ac04a800b00aa1b8c018804c8023004410a800b00c6023465c856f00f500d6008821503a602541018035005e00440e982150412025410180610016100c35e8222802308540178011010a08540058013238a16ec040408d842a00ba008c21500160234334805d00fe004401f8f6a811b08540178013011a002c055408d804e15b4334821500160174047408580c201dc0334081841201dc575403583a2073c01a402f805e33040988cc729463272017c01d0016) (q (ReplayFast.packedGroup 4 0x1340038015000601fc0088041000a10ec7dc846f012200c40058033003100460038011002a000c03f804b0039004600a800300fe00440158049044e017c0164011802a000c03f800711360244036400780ba000e00880070006005c035801305c20012009c015061a020c01b4011800e000c008830d002e01ac17080368023000c170824e800f001c00b806b000600540088047048a09b412481108023000c170802b04aa010421d86ff0086009c4a440078006005c00382e1049e0c3400a854b073e004cad0801a800f000c170824a8007004400a80f50006001c04b4019807223ec01a40038022005401280190266000a00cc01500220094014834301120c34017824500a2261401b82b525d6007c00c8033025d00be0088015008e092a012c04f002300f4003803d0026005c035801504ea00ec022824f000a05749f38025130a14e44b686ff00220c9446e402585ba0abc158802f0c320092022c03b262600ec161898508020ad201dc01304ea005c035803b0142554c276403d84aa011412a82d5049a004c00b806b00764f2401e4015812a0052028c06b1eb50136035801680970aec188403d8f060282002c0051a05002e13b800a802300f40084049800a315a021c8a1002101060028e788077001473f4039a906004201bc0052c25) (ReplayFast.packedGroup 1 0x4001801700d6005403f805d001a003a000c0150006005c03580010472008c002802100ba00fc0868008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38024 : (runProg 6 (evenMask 217) (s38024,get4 s38024 0) p38024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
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
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z6972,(R u1 Z3 1)⟩,⟨Z951,(R Z4764 u78 78),Z7628,Z951⟩,⟨Z2119,(R (R Z5186 u78 78) u126 126),Z2119,Z2119⟩,⟨(R u104 Z2899 104),Z5833,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z164,(R Z4004 u93 93),Z7114,Z164⟩,⟨Z1153,Z4881,Z1153,Z1153⟩,⟨Z2339,(R Z5309 u126 126),Z2339,Z2339⟩,⟨Z3108,(R Z6203 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z378 u40 40),(R Z4176 u78 78),(R Z7230 u82 82),(R Z378 u40 40)⟩,⟨(R u26 Z1408 26),(R (R (R Z4992 u76 76) u93 93) u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2529 113),(R (R Z5608 u100 100) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z6688 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R Z4562 u100 100),Z7488,(R u15 Z622 15)⟩,⟨Z1871,(R Z5094 u78 78),Z1871,Z1871⟩,⟨Z2686,(R (R Z5756 u100 100) u102 102),Z2686,Z2686⟩,⟨Z3569,Z6819,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,Z7015,(R u65 Z29 65)⟩,⟨Z976,(R Z4783 u126 126),Z7686,Z976⟩,⟨Z2146,(R Z5237 u100 100),Z2146,Z2146⟩,⟨Z2961,Z5853,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),Z4044,Z7150,(R u1 Z213 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4900 u126 126),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2357,(R Z5448 u93 93),Z2357,Z2357⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z6371 u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4220 u102 102),(R Z7264 u82 82),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5019 u76 76) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z5630,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z6735,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4618 u102 102) u126 126),(R Z7523 u88 88),(R u15 Z730 15)⟩,⟨Z1923,(R Z5124 u78 78),Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R Z5775 u100 100),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R (R Z6869 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7044 u82 82),(R u65 Z62 65)⟩,⟨Z996,Z4833,Z7768,Z996⟩,⟨Z2180,(R Z5256 u93 93),Z2180,Z2180⟩,⟨(R (R Z3016 u90 90) u126 126),Z5991,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4098 u76 76),(R Z7176 u82 82),(R Z268 u22 22)⟩,⟨(R u26 Z1297 26),(R (R Z4919 u76 76) u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5477 u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3241 63),Z6540,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4354,(R Z7290 u82 82),(R u26 Z478 26)⟩,⟨Z1736,(R Z5038 u76 76),Z1736,Z1736⟩,⟨(R u49 Z2598 49),(R (R Z5665 u93 93) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z6756 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),Z4710,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z755 79)⟩,⟨(R u104 Z2006 104),(R (R Z5153 u78 78) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2778 u22 22),(R Z5791 u102 102),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3665,Z6897,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R Z7086 u88 88),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R Z4863 u100 100),Z7817,(R Z1046 u22 22)⟩,⟨(R Z2238 u108 108),(R Z5282 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),Z6096,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4141 u78 78) u93 93),(R (R Z7205 u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z4957 u76 76) u102 102),Z1371,Z1371⟩,⟨(R Z2477 u44 44),(R Z5502 u126 126),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),Z6616,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4476 u93 93) u100 100),Z7374,(R u79 Z556 79)⟩,⟨Z1788,(R Z5060 u78 78),Z1788,Z1788⟩,⟨Z2655,(R Z5690 u93 93),Z2655,Z2655⟩,⟨Z3517,(R Z6794 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4744 u76 76),Z7595,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5170 u78 78),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z2850 127),(R (R Z5810 u102 102) u126 126),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3708,Z6929,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z6981,(R u1 Z9 1)⟩,⟨Z963,Z4769,Z7644,Z963⟩,⟨Z2128,(R Z5190 u78 78),Z2128,Z2128⟩,⟨(R u49 Z2920 49),(R Z5837 u126 126),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4016 u102 102),(R (R Z7132 u44 44) u108 108),(R Z188 u76 76)⟩,⟨Z1168,Z4887,Z1168,Z1168⟩,⟨Z2343,(R Z5431 u93 93),Z2343,Z2343⟩,⟨(R Z3118 u108 108),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4184 u78 78),(R Z7237 u82 82),(R u104 Z392 104)⟩,⟨(R u96 Z1425 96),(R (R Z4996 u76 76) u93 93),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2533 113),(R Z5612 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z6714 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R Z4577 u100 100),(R Z7497 u88 88),(R u79 Z659 79)⟩,⟨Z1892,(R Z5098 u78 78),Z1892,Z1892⟩,⟨Z2695,(R (R (R Z5760 u100 100) u102 102) u126 126),Z2695,Z2695⟩,⟨Z3575,Z6828,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7030 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z980,(R Z4804 u102 102),Z7744,Z980⟩,⟨Z2156,Z5243,Z2156,Z2156⟩,⟨(R u26 Z2972 26),Z5858,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4052 u76 76) u78 78),Z7162,(R u65 Z227 65)⟩,⟨Z1235,(R (R Z4904 u76 76) u78 78),Z1235,Z1235⟩,⟨Z2361,(R Z5452 u93 93),Z2361,Z2361⟩,⟨(R Z3200 u30 30),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4238,(R Z7270 u82 82),(R u65 Z450 65)⟩,⟨Z1659,(R (R Z5023 u76 76) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z5635,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R (R Z6743 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R Z7529 u88 88),(R u15 Z735 15)⟩,⟨Z1932,(R (R (R Z5129 u78 78) u93 93) u102 102),Z1932,Z1932⟩,⟨(R u113 Z2738 113),(R Z5779 u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R (R Z6877 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7050 u82 82),(R u65 Z68 65)⟩,⟨Z1016,(R (R Z4839 u93 93) u100 100),(R (R Z7788 u44 44) u108 108),Z1016⟩,⟨(R Z2184 u108 108),(R Z5270 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3023 63),Z6008,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4111 u76 76),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z273 u22 22)⟩,⟨(R u26 Z1304 26),(R (R Z4925 u76 76) u93 93),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5484,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3248 127),Z6555,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4424 u93 93),(R Z7308 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5045 u76 76),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z5670 u93 93) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R Z6762 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),Z4722,(R Z7561 u88 88),(R u15 Z760 15)⟩,⟨(R u104 Z2013 104),(R (R Z5157 u78 78) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z5797 u102 102),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3680,(R Z6901 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3927 u93 93),(R Z7092 u88 88),(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),(R (R Z4867 u100 100) u126 126),(R (R Z7843 u44 44) u108 108),(R u86 Z1059 86)⟩,⟨Z2300,Z5292,Z2300,Z2300⟩,⟨Z3071,Z6119,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4150 u78 78) u100 100),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u79 Z344 79)⟩,⟨(R Z1388 u95 95),(R Z4964 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u104 Z2495 104),Z5506,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3272 63),(R (R Z6656 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z576,(R Z4492 u93 93),Z7392,Z576⟩,⟨(R Z1812 u100 100),(R Z5065 u78 78),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2662,(R Z5698 u93 93),Z2662,Z2662⟩,⟨Z3536,(R Z6802 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u26 Z878 26),(R Z4749 u76 76),Z7604,(R u26 Z878 26)⟩,⟨Z2096,(R Z5174 u78 78),Z2096,Z2096⟩,⟨Z2860,(R Z5814 u102 102),Z2860,Z2860⟩,⟨Z3716,(R Z6949 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z6998,(R u65 Z21 65)⟩,⟨Z967,(R Z4775 u102 102),(R (R Z7662 u44 44) u108 108),Z967⟩,⟨Z2134,(R Z5210 u93 93),Z2134,Z2134⟩,⟨(R u113 Z2943 113),Z5843,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4028,Z7136,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4892,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2348,Z5437,Z2348,Z2348⟩,⟨(R Z3122 u108 108),(R (R Z6276 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z406,Z4202,(R (R (R Z7252 u44 44) u82 82) u108 108),Z406⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5000 u76 76) u93 93),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z5616 u100 100) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,Z6721,Z3372,Z3372⟩⟩,⟨⟨Z693,(R (R Z4585 u100 100) u126 126),(R Z7502 u88 88),Z693⟩,⟨Z1897,(R (R Z5115 u78 78) u93 93),Z1897,Z1897⟩,⟨(R Z2699 u100 100),(R Z5764 u100 100),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3591,Z6846,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7035,(R u1 Z38 1)⟩,⟨Z984,Z4809,(R (R Z7759 u44 44) u108 108),Z984⟩,⟨(R Z2162 u44 44),(R (R Z5248 u93 93) u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u26 Z2981 26),Z5864,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4072 u76 76),(R (R Z7166 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R (R Z1283 u90 90) u93 93),(R (R (R Z4911 u76 76) u78 78) u100 100),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨Z2365,(R Z5466 u100 100),Z2365,Z2365⟩,⟨(R u63 Z3232 63),Z6412,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4248,(R Z7282 u82 82),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5027 u76 76) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z5647,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,Z6747,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z742 79),Z4656,(R Z7535 u88 88),(R u79 Z742 79)⟩,⟨Z1942,(R (R Z5135 u78 78) u93 93),Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R Z5783 u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,Z6883,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,Z7055,(R u1 Z91 1)⟩,⟨(R Z1020 u82 82),(R Z4845 u93 93),Z7796,(R Z1020 u82 82)⟩,⟨(R Z2188 u108 108),(R Z5274 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3036 63),Z6019,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z300,(R (R Z4118 u76 76) u126 126),(R Z7187 u82 82),Z300⟩,⟨Z1341,(R Z4930 u76 76),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5491,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6579,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4444,(R (R Z7338 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1765,(R (R Z5050 u76 76) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R Z5676 u93 93) u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z6769,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4733 u76 76) u78 78),(R Z7565 u88 88),(R u15 Z767 15)⟩,⟨(R u104 Z2065 104),(R (R Z5161 u78 78) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),(R (R Z5801 u102 102) u126 126),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R Z6907 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z146,(R Z3976 u76 76),Z7097,Z146⟩,⟨(R u86 Z1112 86),(R Z4872 u102 102),(R (R Z7847 u44 44) u108 108),(R u86 Z1112 86)⟩,⟨Z2319,(R Z5297 u126 126),Z2319,Z2319⟩,⟨Z3093,Z6147,Z3093,Z3093⟩⟩,⟨⟨Z354,(R Z4158 u78 78),(R (R Z7214 u82 82) u88 88),Z354⟩,⟨(R Z1393 u95 95),(R (R Z4982 u76 76) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2511 49),(R (R Z5589 u93 93) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),Z6672,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4502 u93 93),(R Z7403 u88 88),(R Z588 u44 44)⟩,⟨Z1817,(R Z5069 u78 78),Z1817,Z1817⟩,⟨Z2667,(R Z5703 u93 93),Z2667,Z2667⟩,⟨Z3545,Z6806,Z3545,Z3545⟩⟩,⟨⟨Z925,(R Z4755 u78 78),Z7611,Z925⟩,⟨Z2107,(R Z5178 u78 78),Z2107,Z2107⟩,⟨(R Z2882 u40 40),Z5821,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3733,(R Z6956 u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,Z7007,(R u65 Z25 65)⟩,⟨Z972,Z4779,(R (R Z7679 u44 44) u108 108),Z972⟩,⟨Z2142,Z5218,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z5849 u126 126),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4036,Z7144,(R u1 Z201 1)⟩,⟨Z1189,Z4896,Z1189,Z1189⟩,⟨Z2352,(R Z5442 u126 126),Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R (R Z6332 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4214 u100 100),(R Z7256 u82 82),(R u1 Z426 1)⟩,⟨(R Z1470 u30 30),(R (R Z5014 u76 76) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R Z5622 u102 102),Z2541,Z2541⟩,⟨Z3380,Z6730,Z3380,Z3380⟩⟩,⟨⟨(R Z697 u30 30),(R Z4596 u102 102),(R Z7509 u88 88),(R Z697 u30 30)⟩,⟨(R Z1918 u102 102),(R Z5120 u78 78),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R Z5770 u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R (R Z6858 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R Z7039 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z988,(R Z4828 u100 100),Z7764,Z988⟩,⟨Z2170,(R Z5252 u93 93),Z2170,Z2170⟩,⟨(R Z3012 u126 126),(R Z5870 u126 126),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z249,(R (R Z4084 u76 76) u100 100),Z7170,Z249⟩,⟨(R u26 Z1290 26),(R (R Z4915 u76 76) u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2369,(R Z5471 u100 100),Z2369,Z2369⟩,⟨(R u63 Z3236 63),(R (R Z6475 u44 44) u108 108),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z472,(R Z4322 u93 93),(R (R (R Z7286 u44 44) u82 82) u108 108),Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5032 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5651 u126 126),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,(R Z6751 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R Z7544 u88 88),(R u79 Z747 79)⟩,⟨Z1990,(R (R Z5149 u78 78) u100 100),Z1990,Z1990⟩,⟨Z2756,(R (R Z5787 u100 100) u126 126),Z2756,Z2756⟩,⟨Z3654,Z6891,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,Z7080,(R u1 Z104 1)⟩,⟨Z1037,(R (R Z4859 u100 100) u102 102),(R (R Z7810 u44 44) u108 108),Z1037⟩,⟨Z2229,(R Z5278 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z6064,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4124 u78 78),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1364,(R (R Z4936 u76 76) u126 126),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5497,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6608,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4464,Z7359,(R u15 Z531 15)⟩,⟨Z1782,(R Z5054 u76 76),Z1782,Z1782⟩,⟨Z2645,(R Z5683 u93 93),Z2645,Z2645⟩,⟨Z3500,Z6776,Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R Z4739 u76 76) u93 93),Z7588,Z811⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5165 u78 78),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z5806 u102 102) u126 126),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3701,(R Z6914 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,Z3984,Z7104,Z159⟩,⟨Z1130,Z4876,Z7852,Z1130⟩,⟨Z2329,Z5303,Z2329,Z2329⟩,⟨(R Z3097 u44 44),Z6167,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z370,(R Z4172 u78 78),(R Z7219 u82 82),Z370⟩,⟨(R u26 Z1398 26),(R Z4987 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2525 113),(R Z5594 u93 93),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z6680 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z618,(R (R Z4510 u93 93) u126 126),(R (R Z7448 u44 44) u108 108),Z618⟩,⟨Z1834,(R Z5089 u78 78),Z1834,Z1834⟩,⟨Z2678,(R (R Z5707 u93 93) u126 126),Z2678,Z2678⟩,⟨Z3551,Z6814,Z3551,Z3551⟩⟩,⟨⟨Z941,(R Z4760 u78 78),(R (R Z7624 u44 44) u108 108),Z941⟩,⟨Z2112,(R (R Z5182 u78 78) u126 126),Z2112,Z2112⟩,⟨Z2886,Z5828,Z2886,Z2886⟩,⟨Z3745,(R (R Z6966 u44 44) u108 108),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z6974,(R u1 Z4 1)⟩,⟨Z952,(R Z4765 u78 78),Z7630,Z952⟩,⟨Z2121,(R Z5187 u78 78),Z2121,Z2121⟩,⟨(R u104 Z2902 104),(R Z5834 u126 126),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z165,(R Z4010 u100 100),Z7117,Z165⟩,⟨Z1154,(R Z4882 u126 126),Z1154,Z1154⟩,⟨Z2340,Z5310,Z2340,Z2340⟩,⟨Z3110,(R Z6211 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R Z379 u40 40),(R Z4178 u78 78),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z379 u40 40)⟩,⟨(R u26 Z1409 26),(R (R (R Z4993 u76 76) u93 93) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2530 113),(R Z5609 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z6695,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z634 15),(R Z4564 u100 100),(R Z7489 u88 88),(R u15 Z634 15)⟩,⟨Z1873,(R Z5095 u78 78),Z1873,Z1873⟩,⟨Z2688,(R (R Z5757 u100 100) u102 102),Z2688,Z2688⟩,⟨Z3570,(R (R Z6824 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R (R Z7027 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z977,Z4800,(R (R Z7736 u44 44) u108 108),Z977⟩,⟨Z2153,(R Z5238 u102 102),Z2153,Z2153⟩,⟨Z2965,Z5854,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4046 u126 126),Z7151,(R u65 Z221 65)⟩,⟨(R Z1205 u22 22),Z4901,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2358,(R Z5449 u93 93),Z2358,Z2358⟩,⟨Z3194,(R Z6379 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z5020 u76 76) u100 100) u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2546 49),(R Z5631 u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,Z6736,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4620 u102 102) u126 126),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u15 Z731 15)⟩,⟨Z1929,(R Z5125 u78 78),Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R Z5776 u100 100),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,(R (R Z6874 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7045 u82 82),(R u65 Z63 65)⟩,⟨Z1004,Z4834,(R (R Z7771 u44 44) u108 108),Z1004⟩,⟨Z2181,(R (R Z5257 u93 93) u126 126),Z2181,Z2181⟩,⟨(R (R Z3017 u90 90) u126 126),Z5992,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4100 u76 76),(R Z7178 u82 82),(R Z270 u22 22)⟩,⟨(R u26 Z1298 26),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z5478 u102 102),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3242 63),Z6548,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4357,(R Z7291 u82 82),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1737,(R Z5039 u76 76),Z1737,Z1737⟩,⟨(R u49 Z2609 49),(R (R Z5667 u93 93) u100 100),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,(R (R (R Z6759 u44 44) u82 82) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4714,(R (R (R Z7558 u44 44) u88 88) u108 108),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z2007 104),(R (R Z5154 u78 78) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2779 u22 22),(R Z5792 u102 102),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3666,Z6898,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R Z7087 u88 88),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R Z4864 u100 100),(R (R Z7833 u44 44) u108 108),(R Z1048 u22 22)⟩,⟨(R Z2240 u108 108),(R Z5283 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6103 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4142 u78 78) u93 93),(R (R Z7206 u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1375,(R Z4959 u76 76),Z1375,Z1375⟩,⟨(R Z2478 u40 40),Z5503,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),Z6623,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4480 u93 93) u102 102),Z7385,(R u79 Z557 79)⟩,⟨Z1789,(R (R Z5061 u78 78) u93 93),Z1789,Z1789⟩,⟨Z2656,(R Z5691 u93 93),Z2656,Z2656⟩,⟨Z3519,(R Z6796 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4745 u76 76),Z7596,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R (R Z5171 u78 78) u126 126),Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z5811 u102 102),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,(R (R Z6941 u44 44) u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z6993,(R u1 Z18 1)⟩,⟨Z964,Z4771,(R (R Z7647 u44 44) u108 108),Z964⟩,⟨Z2130,(R (R Z5191 u78 78) u126 126),Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z5839,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4018,Z7133,(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,(R Z4888 u126 126),Z1171,Z1171⟩,⟨Z2344,(R Z5433 u100 100),Z2344,Z2344⟩,⟨Z3119,(R Z6219 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4186 u78 78) u126 126),(R Z7248 u82 82),(R u104 Z394 104)⟩,⟨(R u96 Z1427 96),(R (R Z4997 u76 76) u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2534 113),(R Z5613 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z6717 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4578 u100 100),(R Z7498 u88 88),(R (R Z669 u78 78) u93 93)⟩,⟨Z1893,(R Z5099 u78 78),Z1893,Z1893⟩,⟨(R Z2696 u100 100),(R Z5761 u100 100),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3578,Z6840,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z7032,Z35⟩,⟨Z981,Z4806,Z7746,Z981⟩,⟨(R Z2157 u44 44),Z5244,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2977,(R Z5859 u126 126),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z232 65),(R Z4054 u76 76),(R (R Z7163 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u26 Z1236 26),(R (R Z4906 u76 76) u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2362,(R (R Z5453 u93 93) u126 126),Z2362,Z2362⟩,⟨(R Z3201 u30 30),(R Z6387 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4241,(R Z7271 u82 82),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5024 u76 76) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z5639,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z6744,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),Z4644,(R Z7530 u88 88),(R u15 Z737 15)⟩,⟨Z1933,(R (R Z5130 u78 78) u93 93),Z1933,Z1933⟩,⟨(R u113 Z2739 113),(R Z5780 u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,Z6880,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7051 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4840 u93 93) u102 102),(R (R Z7789 u44 44) u108 108),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2185 u108 108),(R Z5271 u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6011 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4114 u76 76),(R Z7184 u82 82),(R u86 Z276 86)⟩,⟨(R u26 Z1308 26),(R (R Z4927 u76 76) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5486,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6559,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4430 u100 100),(R (R (R Z7315 u44 44) u88 88) u108 108),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5046 u76 76) u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),(R (R (R Z5671 u93 93) u100 100) u126 126),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z6763 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),(R Z4726 u126 126),(R Z7562 u88 88),(R u15 Z762 15)⟩,⟨Z2015,(R (R Z5158 u78 78) u102 102),Z2015,Z2015⟩,⟨Z2806,(R Z5798 u102 102),Z2806,Z2806⟩,⟨Z3682,(R (R Z6903 u82 82) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R Z7093 u88 88),(R u65 Z130 65)⟩,⟨(R Z1075 u93 93),(R Z4869 u102 102),(R (R Z7844 u44 44) u108 108),(R Z1075 u93 93)⟩,⟨Z2303,Z5294,Z2303,Z2303⟩,⟨Z3082,Z6123,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4152 u78 78) u100 100),(R (R Z7211 u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R Z1389 u95 95),(R (R Z4965 u76 76) u126 126),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2503 u108 108),(R Z5507 u126 126),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),Z6659,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z579,(R Z4496 u93 93),Z7395,Z579⟩,⟨(R Z1813 u100 100),(R Z5066 u78 78),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2664,(R Z5699 u93 93),Z2664,Z2664⟩,⟨Z3539,(R Z6803 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4750 u76 76) u126 126),(R (R Z7607 u44 44) u108 108),(R Z887 u22 22)⟩,⟨Z2102,(R Z5175 u78 78),Z2102,Z2102⟩,⟨Z2872,(R (R Z5815 u102 102) u126 126),Z2872,Z2872⟩,⟨Z3719,(R Z6951 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z6999,(R u65 Z22 65)⟩,⟨Z969,Z4776,Z7665,Z969⟩,⟨Z2135,(R Z5212 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z5845,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4030,Z7137,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4893 u126 126),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2349,Z5438,Z2349,Z2349⟩,⟨(R Z3123 u108 108),Z6311,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4206 u93 93),(R Z7253 u82 82),(R u1 Z411 1)⟩,⟨Z1467,(R (R (R Z5001 u76 76) u93 93) u126 126),Z1467,Z1467⟩,⟨(R u113 Z2538 113),(R Z5618 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3373,(R (R Z6726 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4586 u100 100) u126 126),(R Z7503 u88 88),(R Z694 u30 30)⟩,⟨Z1911,(R (R Z5117 u78 78) u100 100),Z1911,Z1911⟩,⟨Z2700,(R Z5765 u100 100),Z2700,Z2700⟩,⟨Z3593,Z6847,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,Z7036,(R u1 Z39 1)⟩,⟨Z985,Z4810,(R (R Z7760 u44 44) u108 108),Z985⟩,⟨Z2167,(R (R Z5249 u93 93) u102 102),Z2167,Z2167⟩,⟨(R u26 Z2984 26),(R Z5865 u126 126),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4074 u76 76) u93 93),Z7167,(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z4912 u76 76) u78 78) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2366,(R Z5467 u100 100),Z2366,Z2366⟩,⟨(R u63 Z3233 63),(R (R Z6431 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4250 u126 126),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u26 Z465 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5028 u76 76) u102 102) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z5648,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,(R Z6748 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z743 79),Z4660,(R Z7538 u88 88),(R u79 Z743 79)⟩,⟨Z1943,(R (R Z5136 u78 78) u93 93),Z1943,Z1943⟩,⟨Z2750,(R Z5784 u100 100),Z2750,Z2750⟩,⟨Z3649,(R Z6884 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R (R Z7063 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z1021 u88 88),(R Z4846 u93 93),(R (R Z7803 u44 44) u108 108),(R Z1021 u88 88)⟩,⟨Z2189,(R Z5275 u100 100),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6028,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4119 u76 76) u126 126),(R (R Z7188 u82 82) u88 88),(R u15 Z305 15)⟩,⟨Z1343,(R Z4933 u76 76),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5492,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6583 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,Z7340,(R u15 Z519 15)⟩,⟨Z1770,(R Z5051 u76 76),Z1770,Z1770⟩,⟨(R u113 Z2634 113),(R (R Z5677 u93 93) u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,Z6770,Z3495,Z3495⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4734 u76 76),(R Z7566 u88 88),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2066 104),(R (R Z5162 u78 78) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2834 127),(R Z5802 u102 102),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3688,(R Z6909 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z148,(R Z3978 u78 78),Z7098,Z148⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4873 u102 102),(R (R Z7848 u44 44) u108 108),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2326,Z5299,Z2326,Z2326⟩,⟨(R Z3094 u44 44),(R (R Z6151 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z356,(R Z4164 u78 78),(R Z7215 u82 82),Z356⟩,⟨Z1394,(R Z4983 u76 76),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z5591 u93 93),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z6675 u44 44) u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4503 u93 93),(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z589 u44 44)⟩,⟨Z1821,(R Z5070 u78 78),Z1821,Z1821⟩,⟨Z2669,(R (R Z5704 u93 93) u126 126),Z2669,Z2669⟩,⟨Z3546,Z6808,Z3546,Z3546⟩⟩,⟨⟨Z926,(R (R Z4756 u78 78) u93 93),(R (R Z7618 u44 44) u108 108),Z926⟩,⟨Z2108,(R Z5179 u78 78),Z2108,Z2108⟩,⟨(R Z2883 u40 40),(R Z5822 u126 126),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3735,(R Z6957 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R (R Z7011 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z973,Z4780,(R (R Z7680 u44 44) u108 108),Z973⟩,⟨Z2143,Z5220,Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z5850,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4038,(R (R Z7147 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1192,(R Z4897 u126 126),Z1192,Z1192⟩,⟨Z2353,(R (R Z5444 u93 93) u100 100),Z2353,Z2353⟩,⟨(R u63 Z3140 63),Z6335,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4215 u100 100),(R Z7257 u82 82),(R u65 Z434 65)⟩,⟨(R Z1471 u30 30),(R (R Z5015 u76 76) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),(R Z5623 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z6731 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z726 15),(R Z4606 u102 102),(R Z7510 u88 88),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),(R Z5121 u78 78),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2713 49),(R Z5771 u100 100),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R Z7040 u82 82),(R u1 Z43 1)⟩,⟨Z989,(R Z4829 u102 102),Z7765,Z989⟩,⟨Z2171,(R Z5253 u93 93),Z2171,Z2171⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z5871 u126 126),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z251,(R Z4092 u76 76),Z7171,Z251⟩,⟨(R u26 Z1291 26),(R (R Z4916 u76 76) u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2370,(R (R Z5472 u100 100) u126 126),Z2370,Z2370⟩,⟨(R u63 Z3237 63),(R (R Z6476 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4332 u100 100),(R Z7287 u82 82),(R u26 Z473 26)⟩,⟨Z1712,(R Z5033 u76 76),Z1712,Z1712⟩,⟨(R Z2593 u82 82),(R Z5652 u126 126),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3455,(R Z6752 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),Z4688,(R Z7545 u88 88),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R (R Z5150 u78 78) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2767,(R (R Z5788 u100 100) u126 126),Z2767,Z2767⟩,⟨Z3656,Z6892,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7081,(R u65 Z115 65)⟩,⟨Z1038,(R Z4860 u100 100),(R (R Z7811 u44 44) u108 108),Z1038⟩,⟨Z2230,(R Z5279 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3051 127),Z6072,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4130 u78 78),(R Z7201 u82 82),(R u79 Z328 79)⟩,⟨Z1366,(R Z4953 u76 76),Z1366,Z1366⟩,⟨Z2454,(R Z5498 u126 126),Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R (R Z6611 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4466 u126 126),(R (R Z7365 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1783,(R (R Z5055 u76 76) u126 126),Z1783,Z1783⟩,⟨Z2647,(R Z5685 u93 93),Z2647,Z2647⟩,⟨Z3501,Z6777,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4741 u76 76) u100 100),(R (R Z7592 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5166 u78 78),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2846 127),(R Z5807 u102 102),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,(R Z6915 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,Z3998,Z7105,Z160⟩,⟨Z1132,Z4877,Z1132,Z1132⟩,⟨Z2330,Z5304,Z2330,Z2330⟩,⟨Z3099,(R Z6175 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R Z375 u40 40),(R Z4173 u78 78),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z375 u40 40)⟩,⟨Z1402,(R Z4988 u76 76),Z1402,Z1402⟩,⟨(R u113 Z2526 113),(R Z5595 u93 93),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z6683 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4512 u93 93) u126 126),(R (R Z7479 u44 44) u108 108),(R u15 Z619 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5090 u78 78) u93 93),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2680,(R (R Z5753 u100 100) u102 102),Z2680,Z2680⟩,⟨Z3563,Z6815,Z3563,Z3563⟩⟩,⟨⟨Z948,(R Z4761 u78 78),(R (R Z7625 u44 44) u108 108),Z948⟩,⟨Z2113,(R Z5183 u78 78),Z2113,Z2113⟩,⟨(R u104 Z2888 104),Z5830,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3746,Z6967,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R (R Z6977 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z960,(R Z4766 u78 78),Z7631,Z960⟩,⟨Z2122,(R Z5188 u78 78),Z2122,Z2122⟩,⟨(R Z2907 u88 88),Z5835,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z173,(R Z4012 u100 100),Z7128,Z173⟩,⟨Z1155,Z4885,Z1155,Z1155⟩,⟨Z2341,(R Z5311 u126 126),Z2341,Z2341⟩,⟨Z3112,(R Z6212 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u104 Z383 104),(R Z4180 u78 78),(R Z7234 u82 82),(R u104 Z383 104)⟩,⟨(R u26 Z1410 26),(R (R Z4994 u76 76) u93 93),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2531 113),(R Z5610 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z6700,Z3326,Z3326⟩⟩,⟨⟨Z643,(R Z4570 u100 100),(R Z7491 u88 88),Z643⟩,⟨Z1875,(R Z5096 u78 78),Z1875,Z1875⟩,⟨Z2691,(R (R Z5758 u100 100) u102 102),Z2691,Z2691⟩,⟨Z3572,Z6826,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R (R Z7028 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z978,(R Z4801 u93 93),Z7740,Z978⟩,⟨Z2154,Z5240,Z2154,Z2154⟩,⟨Z2966,(R Z5856 u126 126),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z225 65),(R Z4048 u126 126),(R (R Z7158 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4902 u126 126),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2359,(R Z5450 u93 93),Z2359,Z2359⟩,⟨Z3198,(R Z6380 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4228,(R Z7268 u82 82),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5021 u76 76) u102 102),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2547 49),Z5632,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,Z6738,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),Z4634,(R Z7527 u88 88),(R u15 Z732 15)⟩,⟨Z1930,(R (R Z5126 u78 78) u126 126),Z1930,Z1930⟩,⟨(R u113 Z2732 113),(R Z5777 u100 100),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R (R Z6875 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u65 Z65 65)⟩,⟨Z1005,Z4836,(R (R Z7782 u44 44) u108 108),Z1005⟩,⟨Z2182,(R (R Z5268 u100 100) u102 102),Z2182,Z2182⟩,⟨Z3018,Z5999,Z3018,Z3018⟩⟩,⟨⟨(R Z271 u22 22),(R Z4106 u76 76),(R Z7180 u82 82),(R Z271 u22 22)⟩,⟨(R u26 Z1302 26),(R Z4922 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5479 u102 102),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3244 63),(R (R Z6551 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4362,(R Z7292 u82 82),(R (R Z507 u76 76) u78 78)⟩,⟨Z1758,(R Z5040 u76 76),Z1758,Z1758⟩,⟨(R u49 Z2610 49),(R (R Z5668 u93 93) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z6760 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z758,(R Z4718 u126 126),(R (R (R Z7559 u44 44) u88 88) u108 108),Z758⟩,⟨(R u104 Z2009 104),(R (R Z5155 u78 78) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u86 Z2783 86),(R Z5794 u102 102),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3668,Z6899,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R Z4865 u100 100),(R (R Z7836 u44 44) u108 108),(R u86 Z1052 86)⟩,⟨Z2241,(R (R Z5284 u102 102) u126 126),Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6107,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4143 u78 78) u93 93),(R (R Z7207 u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1376,(R Z4962 u76 76),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u44 44),Z5504,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),Z6624,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4482 u93 93),(R (R Z7388 u44 44) u108 108),(R Z562 u76 76)⟩,⟨Z1791,(R (R Z5063 u78 78) u100 100),Z1791,Z1791⟩,⟨Z2658,(R (R Z5692 u93 93) u126 126),Z2658,Z2658⟩,⟨Z3524,(R Z6798 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4747 u76 76),(R (R Z7600 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,(R Z5172 u78 78),Z2084,Z2084⟩,⟨Z2855,(R Z5812 u102 102),Z2855,Z2855⟩,⟨Z3713,(R Z6946 u88 88),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R (R Z6996 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z965,(R Z4772 u93 93),Z7650,Z965⟩,⟨Z2131,(R (R Z5192 u78 78) u126 126),Z2131,Z2131⟩,⟨(R u49 Z2932 49),Z5841,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4020,Z7134,(R Z190 u100 100)⟩,⟨Z1174,Z4890,Z1174,Z1174⟩,⟨Z2345,(R Z5434 u102 102),Z2345,Z2345⟩,⟨(R Z3120 u108 108),Z6255,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4188 u78 78) u126 126),(R Z7249 u82 82),(R u104 Z397 104)⟩,⟨Z1429,(R (R Z4998 u76 76) u93 93),Z1429,Z1429⟩,⟨(R u113 Z2535 113),(R Z5614 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,Z6718,Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4580 u100 100),(R Z7499 u88 88),Z689⟩,⟨Z1894,(R Z5100 u78 78),Z1894,Z1894⟩,⟨(R Z2697 u100 100),(R Z5762 u100 100),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3579,(R (R Z6843 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,Z7033,(R u1 Z36 1)⟩,⟨Z982,Z4807,(R (R Z7754 u44 44) u108 108),Z982⟩,⟨(R Z2159 u44 44),Z5245,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2978 26),Z5860,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4062 u76 76),(R (R Z7164 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u26 Z1241 26),(R (R Z4908 u76 76) u78 78),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2363,(R (R Z5464 u100 100) u102 102),Z2363,Z2363⟩,⟨(R Z3202 u30 30),(R Z6399 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z455,Z4242,(R (R (R Z7278 u44 44) u82 82) u108 108),Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5025 u76 76) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z5643,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,Z6745,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z739 15),(R Z4648 u126 126),(R Z7533 u88 88),(R u15 Z739 15)⟩,⟨Z1934,(R (R Z5131 u78 78) u93 93),Z1934,Z1934⟩,⟨(R u113 Z2743 113),(R Z5781 u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,Z6881,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,(R Z7052 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4842 u93 93),(R (R Z7790 u44 44) u108 108),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2186 u108 108),(R Z5272 u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6012 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4116 u76 76),(R Z7185 u82 82),(R u86 Z285 86)⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R Z4928 u76 76) u102 102),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5487 u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6563,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4432 u100 100),(R Z7316 u88 88),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R Z1762 u100 100),(R Z5047 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z5673 u93 93) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z6765 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z763 15),(R Z4730 u126 126),(R Z7563 u88 88),(R u15 Z763 15)⟩,⟨Z2029,(R (R Z5159 u78 78) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z5799 u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,(R Z6904 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z139,Z3963,(R Z7094 u88 88),Z139⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z4870 u102 102),(R (R Z7845 u44 44) u108 108),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2304,Z5295,Z2304,Z2304⟩,⟨Z3086,Z6135,Z3086,Z3086⟩⟩,⟨⟨Z349,(R (R Z4154 u78 78) u102 102),(R (R Z7212 u82 82) u88 88),Z349⟩,⟨(R Z1390 u95 95),(R (R Z4979 u76 76) u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2509 49),(R Z5508 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z6660,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z586,(R Z4498 u93 93),Z7396,Z586⟩,⟨(R Z1814 u100 100),(R Z5067 u78 78),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R Z5700 u93 93),Z2665,Z2665⟩,⟨Z3540,(R Z6804 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z917,(R Z4751 u78 78),Z7609,Z917⟩,⟨Z2104,(R Z5176 u78 78),Z2104,Z2104⟩,⟨Z2874,(R (R Z5816 u102 102) u126 126),Z2874,Z2874⟩,⟨Z3721,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7000,(R u65 Z23 65)⟩,⟨Z970,Z4777,(R (R Z7673 u44 44) u108 108),Z970⟩,⟨Z2136,(R Z5213 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2947 113),Z5847,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,Z4032,(R (R Z7140 u44 44) u108 108),Z194⟩,⟨(R (R Z1180 u88 88) u95 95),Z4894,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2350,Z5439,Z2350,Z2350⟩,⟨Z3124,Z6312,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z4208 u93 93),(R Z7254 u82 82),(R u1 Z415 1)⟩,⟨(R Z1468 u30 30),(R (R (R Z5012 u76 76) u100 100) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2539 113),(R Z5620 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3375,Z6728,Z3375,Z3375⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4587 u100 100) u126 126),(R Z7504 u88 88),(R Z695 u30 30)⟩,⟨Z1912,(R (R Z5118 u78 78) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2705 49),(R Z5766 u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3594,(R (R Z6851 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z7037 u82 82),(R u1 Z40 1)⟩,⟨Z986,Z4811,(R (R Z7761 u44 44) u108 108),Z986⟩,⟨Z2168,(R Z5250 u93 93),Z2168,Z2168⟩,⟨Z2994,(R Z5868 u126 126),Z2994,Z2994⟩⟩,⟨⟨Z244,(R (R Z4076 u76 76) u93 93),Z7168,Z244⟩,⟨(R (R Z1286 u90 90) u93 93),(R (R Z4913 u76 76) u78 78),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨Z2367,(R Z5468 u100 100),Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R (R Z6432 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4252 u126 126),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u26 Z469 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5029 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5649 u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z6749 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),Z4668,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u79 Z744 79)⟩,⟨Z1944,(R (R (R Z5137 u78 78) u93 93) u126 126),Z1944,Z1944⟩,⟨Z2753,(R (R Z5785 u100 100) u126 126),Z2753,Z2753⟩,⟨Z3651,(R Z6887 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,Z7069,(R u1 Z100 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4847 u93 93),(R (R Z7808 u44 44) u108 108),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z5276 u100 100) u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6031,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4120 u76 76) u126 126),(R Z7189 u82 82),(R u15 Z308 15)⟩,⟨Z1362,(R Z4934 u76 76),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5493 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6584 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4454,Z7353,(R u15 Z524 15)⟩,⟨Z1771,(R Z5052 u76 76),Z1771,Z1771⟩,⟨(R u113 Z2635 113),(R (R Z5678 u93 93) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R (R Z6774 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),(R Z4736 u76 76),(R (R Z7573 u44 44) u108 108),(R u79 Z793 79)⟩,⟨(R u104 Z2076 104),(R (R Z5163 u78 78) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2837 127),(R Z5803 u102 102),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,(R Z3980 u78 78),Z7101,Z152⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4874 u102 102),Z7849,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2327,Z5300,Z2327,Z2327⟩,⟨(R Z3095 u44 44),(R (R Z6152 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z359,(R Z4166 u78 78),(R Z7217 u82 82),Z359⟩,⟨(R u26 Z1396 26),(R Z4984 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2518 49),(R Z5592 u93 93),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z6676 u44 44) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4506 u93 93),Z7422,(R Z590 u44 44)⟩,⟨Z1822,(R Z5071 u78 78),Z1822,Z1822⟩,⟨Z2670,(R Z5705 u93 93),Z2670,Z2670⟩,⟨Z3547,Z6809,Z3547,Z3547⟩⟩,⟨⟨Z934,(R (R Z4758 u78 78) u100 100),Z7622,Z934⟩,⟨Z2109,(R Z5180 u78 78),Z2109,Z2109⟩,⟨(R Z2884 u40 40),Z5823,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3739,(R Z6958 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,Z7012,(R u65 Z27 65)⟩,⟨Z974,Z4781,(R (R Z7681 u44 44) u108 108),Z974⟩,⟨Z2144,(R Z5221 u126 126),Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R Z5851 u126 126),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4040,Z7148,(R u1 Z211 1)⟩,⟨Z1201,Z4898,Z1201,Z1201⟩,⟨Z2355,(R (R Z5445 u93 93) u102 102),Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R Z6363 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4216 u100 100),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5017 u76 76) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z5624 u102 102) u126 126),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,Z6732,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z727 15),(R Z4608 u102 102),(R Z7511 u88 88),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),(R Z5122 u78 78),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2717 49),(R Z5772 u100 100),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3620,Z6861,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7041 u82 82),(R u1 Z44 1)⟩,⟨Z990,Z4831,Z7766,Z990⟩,⟨Z2172,(R Z5254 u93 93),Z2172,Z2172⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z5872 u126 126),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z258,(R Z4093 u76 76),Z7172,Z258⟩,⟨(R u26 Z1292 26),(R (R Z4917 u76 76) u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2375,(R Z5474 u102 102),Z2375,Z2375⟩,⟨(R u63 Z3238 63),Z6535,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4346,(R Z7288 u82 82),(R u26 Z475 26)⟩,⟨Z1723,(R (R Z5035 u76 76) u126 126),Z1723,Z1723⟩,⟨Z2594,(R (R (R Z5663 u93 93) u100 100) u102 102),Z2594,Z2594⟩,⟨Z3456,(R Z6754 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),(R Z4692 u126 126),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R (R Z5151 u78 78) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2776 u22 22),(R Z5789 u102 102),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3658,Z6893,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7082 u88 88),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),(R Z4861 u100 100),Z7813,(R Z1044 u22 22)⟩,⟨(R Z2236 u108 108),(R Z5280 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6083 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4138 u78 78),(R (R Z7202 u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1369,(R (R Z4954 u76 76) u93 93),Z1369,Z1369⟩,⟨(R (R Z2475 u40 40) u44 44),Z5499,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6612 u44 44) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4468 u126 126),Z7367,(R u79 Z551 79)⟩,⟨Z1786,(R (R Z5056 u76 76) u126 126),Z1786,Z1786⟩,⟨Z2652,(R (R Z5686 u93 93) u126 126),Z2652,Z2652⟩,⟨Z3505,(R (R Z6788 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4742 u76 76) u102 102),Z7593,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5168 u78 78),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),(R Z5808 u102 102),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3704,(R Z6916 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z161,Z4000,Z7106,Z161⟩,⟨Z1133,Z4878,Z1133,Z1133⟩,⟨Z2331,Z5307,Z2331,Z2331⟩,⟨Z3101,(R Z6195 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R Z376 u40 40),(R Z4174 u78 78),(R Z7223 u82 82),(R Z376 u40 40)⟩,⟨Z1403,(R Z4989 u76 76),Z1403,Z1403⟩,⟨(R u113 Z2527 113),(R Z5596 u93 93),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z6684 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4554 u100 100) u102 102),(R (R Z7480 u44 44) u108 108),(R u15 Z620 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5092 u78 78) u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2682,(R (R Z5754 u100 100) u102 102),Z2682,Z2682⟩,⟨Z3564,Z6816,Z3564,Z3564⟩⟩,⟨⟨Z949,(R Z4762 u78 78),(R (R Z7626 u44 44) u108 108),Z949⟩,⟨Z2115,(R Z5184 u78 78),Z2115,Z2115⟩,⟨(R u104 Z2891 104),(R Z5831 u126 126),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3756,Z6968,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z6980,(R u1 Z8 1)⟩,⟨Z961,(R (R Z4767 u78 78) u126 126),Z7632,Z961⟩,⟨Z2125,(R (R Z5189 u78 78) u126 126),Z2125,Z2125⟩,⟨(R u49 Z2917 49),(R Z5836 u126 126),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z179,(R Z4014 u102 102),Z7129,Z179⟩,⟨Z1167,Z4886,Z1167,Z1167⟩,⟨Z2342,(R Z5312 u126 126),Z2342,Z2342⟩,⟨Z3115,(R (R (R Z6215 u44 44) u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u104 Z386 104),(R Z4182 u78 78),(R Z7235 u82 82),(R u104 Z386 104)⟩,⟨Z1414,(R (R Z4995 u76 76) u93 93),Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R Z5611 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z6713,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R Z4576 u100 100),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u79 Z657 79)⟩,⟨Z1887,(R Z5097 u78 78),Z1887,Z1887⟩,⟨(R Z2694 u100 100),(R (R Z5759 u100 100) u102 102),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3574,Z6827,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7029 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z979,(R Z4803 u100 100),(R (R Z7743 u44 44) u108 108),Z979⟩,⟨Z2155,Z5241,Z2155,Z2155⟩,⟨(R u26 Z2969 26),Z5857,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4050 u76 76) u78 78),Z7159,(R u65 Z226 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4903 u126 126),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2360,(R Z5451 u93 93),Z2360,Z2360⟩,⟨(R Z3199 u30 30),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4232,(R Z7269 u82 82),(R u65 Z449 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5022 u76 76) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),Z5634,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,Z6739,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z734 15),Z4636,(R Z7528 u88 88),(R u15 Z734 15)⟩,⟨Z1931,(R (R (R Z5128 u78 78) u93 93) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2733 113),(R (R Z5778 u100 100) u126 126),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R (R Z6876 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7049 u82 82),(R u65 Z66 65)⟩,⟨Z1006,(R Z4837 u126 126),(R (R Z7787 u44 44) u108 108),Z1006⟩,⟨(R Z2183 u108 108),(R Z5269 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3019 63),Z6007,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4109 u76 76),(R Z7182 u82 82),(R Z272 u22 22)⟩,⟨(R u26 Z1303 26),(R Z4924 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R Z5480 u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3247 63),(R (R Z6552 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4366 u126 126),(R Z7307 u88 88),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5041 u76 76) u126 126),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z5669 u93 93) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z6761 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z759 15),(R Z4720 u126 126),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u15 Z759 15)⟩,⟨(R u104 Z2010 104),(R (R (R Z5156 u78 78) u100 100) u126 126),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u86 Z2792 86),(R Z5796 u102 102),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3670,Z6900,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3903 u78 78),(R Z7091 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R Z4866 u100 100),Z7839,(R u86 Z1053 86)⟩,⟨Z2295,Z5288,Z2295,Z2295⟩,⟨Z3068,(R Z6115 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4144 u78 78) u93 93),(R (R Z7209 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1382,(R Z4963 u76 76),Z1382,Z1382⟩,⟨(R u104 Z2494 104),(R Z5505 u126 126),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3270 63),(R (R Z6655 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z567,(R Z4488 u93 93),(R (R Z7389 u44 44) u108 108),Z567⟩,⟨Z1808,(R (R Z5064 u78 78) u102 102),Z1808,Z1808⟩,⟨Z2661,(R Z5694 u93 93),Z2661,Z2661⟩,⟨Z3525,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4748 u76 76),Z7602,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2086,(R Z5173 u78 78),Z2086,Z2086⟩,⟨Z2859,(R (R Z5813 u102 102) u126 126),Z2859,Z2859⟩,⟨Z3715,(R Z6947 u88 88),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,Z6997,(R u65 Z20 65)⟩,⟨Z966,(R Z4774 u100 100),(R (R Z7655 u44 44) u108 108),Z966⟩,⟨Z2133,Z5209,Z2133,Z2133⟩,⟨(R u113 Z2940 113),(R Z5842 u126 126),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4024,Z7135,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4891,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2347,Z5436,Z2347,Z2347⟩,⟨(R Z3121 u108 108),(R (R Z6275 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z400 u88 88),Z4194,(R Z7251 u82 82),(R Z400 u88 88)⟩,⟨(R u96 Z1438 96),(R (R Z4999 u76 76) u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2536 113),(R Z5615 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,Z6719,Z3359,Z3359⟩⟩,⟨⟨(R Z692 u30 30),(R Z4582 u100 100),(R Z7500 u88 88),(R Z692 u30 30)⟩,⟨Z1896,(R (R Z5101 u78 78) u126 126),Z1896,Z1896⟩,⟨(R Z2698 u100 100),(R Z5763 u100 100),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3589,Z6845,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z7034,(R u1 Z37 1)⟩,⟨Z983,Z4808,Z7756,Z983⟩,⟨(R Z2160 u44 44),(R Z5246 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u26 Z2980 26),Z5863,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4070 u76 76),(R (R Z7165 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z4909 u76 76) u78 78) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2364,(R Z5465 u100 100),Z2364,Z2364⟩,⟨(R Z3203 u30 30),Z6403,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z459,Z4243,(R Z7280 u82 82),Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5026 u76 76) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z5644,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,Z6746,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),Z4652,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u15 Z741 15)⟩,⟨Z1941,(R (R Z5134 u78 78) u93 93),Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R (R Z5782 u100 100) u126 126),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,Z6882,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7054 u88 88),Z88⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4843 u93 93),Z7795,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2187,(R Z5273 u100 100),Z2187,Z2187⟩,⟨(R u63 Z3031 63),Z6015,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4117 u76 76) u126 126),(R Z7186 u82 82),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z4929 u76 76),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5490,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6564,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,Z4440,(R Z7319 u88 88),Z512⟩,⟨(R Z1763 u102 102),(R Z5048 u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z5675 u93 93) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z6767,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z765 15),(R Z4732 u126 126),(R Z7564 u88 88),(R u15 Z765 15)⟩,⟨(R u104 Z2064 104),(R (R Z5160 u78 78) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2815 63),(R Z5800 u102 102),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,(R Z6905 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z3974 u76 76),Z7095,Z141⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z4871 u102 102),(R (R Z7846 u44 44) u108 108),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2318,Z5296,Z2318,Z2318⟩,⟨(R Z3092 u44 44),Z6139,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z353,(R (R Z4156 u78 78) u102 102),(R (R Z7213 u82 82) u88 88),Z353⟩,⟨(R Z1392 u95 95),(R (R Z4981 u76 76) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2510 49),(R (R Z5588 u93 93) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6663,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4500 u93 93),Z7397,(R Z587 u44 44)⟩,⟨(R Z1815 u100 100),(R Z5068 u78 78),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2666,(R Z5702 u93 93),Z2666,Z2666⟩,⟨Z3542,(R Z6805 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z922,(R Z4753 u78 78),Z7610,Z922⟩,⟨Z2105,(R (R Z5177 u78 78) u126 126),Z2105,Z2105⟩,⟨(R Z2880 u40 40),Z5819,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3722,(R Z6955 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7004 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z971,Z4778,(R (R Z7678 u44 44) u108 108),Z971⟩,⟨Z2141,Z5215,Z2141,Z2141⟩,⟨(R u113 Z2952 113),Z5848,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4034,Z7142,(R u1 Z200 1)⟩,⟨Z1188,Z4895,Z1188,Z1188⟩,⟨Z2351,Z5441,Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R (R Z6331 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4213 u100 100),(R Z7255 u82 82),(R u1 Z424 1)⟩,⟨(R Z1469 u30 30),(R (R Z5013 u76 76) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2540 113),(R Z5621 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z6729,Z3378,Z3378⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4588 u100 100) u126 126),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z696 u30 30)⟩,⟨Z1917,(R Z5119 u78 78),Z1917,Z1917⟩,⟨(R u49 Z2706 49),(R (R Z5767 u100 100) u126 126),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z6855,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7038 u82 82),(R u1 Z41 1)⟩,⟨Z987,(R Z4812 u126 126),(R (R Z7762 u44 44) u108 108),Z987⟩,⟨Z2169,(R Z5251 u93 93),Z2169,Z2169⟩,⟨Z3005,Z5869,Z3005,Z3005⟩⟩,⟨⟨Z247,(R (R Z4082 u76 76) u100 100),Z7169,Z247⟩,⟨(R Z1287 u93 93),(R (R Z4914 u76 76) u78 78),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2368,(R Z5469 u100 100),Z2368,Z2368⟩,⟨(R u63 Z3235 63),Z6455,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4318,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5030 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z5650,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R (R Z6750 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R Z4672 u126 126),(R Z7542 u88 88),(R u79 Z746 79)⟩,⟨Z1977,(R (R (R Z5148 u78 78) u100 100) u102 102),Z1977,Z1977⟩,⟨Z2755,(R Z5786 u100 100),Z2755,Z2755⟩,⟨Z3652,Z6888,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R (R Z7077 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1023,(R (R Z4848 u93 93) u126 126),(R (R Z7809 u44 44) u108 108),Z1023⟩,⟨(R Z2214 u44 44),(R Z5277 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6035 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4122 u78 78),(R Z7194 u82 82),(R u15 Z309 15)⟩,⟨Z1363,(R Z4935 u76 76),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5496,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6607,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4458,(R (R Z7357 u44 44) u108 108),(R u15 Z529 15)⟩,⟨Z1772,(R (R Z5053 u76 76) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2636 113),(R (R (R Z5679 u93 93) u102 102) u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,Z6775,Z3498,Z3498⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4738 u76 76),Z7574,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R (R Z5164 u78 78) u102 102) u126 126),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2840 127),(R Z5804 u102 102),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3699,(R Z6913 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z158,Z3982,(R (R Z7102 u44 44) u108 108),Z158⟩,⟨Z1129,(R (R Z4875 u102 102) u126 126),Z7850,Z1129⟩,⟨Z2328,(R Z5302 u126 126),Z2328,Z2328⟩,⟨(R Z3096 u44 44),Z6155,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z365,(R Z4168 u78 78),(R Z7218 u82 82),Z365⟩,⟨(R u26 Z1397 26),(R Z4985 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2524 49),(R Z5593 u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z6679 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z591 u44 44),(R Z4508 u93 93),(R (R Z7429 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1828,(R (R Z5072 u78 78) u126 126),Z1828,Z1828⟩,⟨Z2671,(R (R Z5706 u93 93) u126 126),Z2671,Z2671⟩,⟨Z3550,(R (R Z6813 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z940,(R (R Z4759 u78 78) u102 102),(R (R Z7623 u44 44) u108 108),Z940⟩,⟨Z2110,(R Z5181 u78 78),Z2110,Z2110⟩,⟨(R Z2885 u40 40),Z5824,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3742,Z6959,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,Z7014,(R u65 Z28 65)⟩,⟨Z975,Z4782,Z7684,Z975⟩,⟨Z2145,(R Z5235 u93 93),Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R Z5852 u126 126),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4042,Z7149,(R u1 Z212 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4899,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2356,(R Z5447 u93 93),Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R Z6364 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4218 u102 102),(R Z7262 u82 82),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5018 u76 76) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z5628,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,(R Z6734 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z728 15),(R Z4610 u102 102),(R Z7522 u88 88),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),(R Z5123 u78 78),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z5773 u100 100) u126 126),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z6862,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7043 u82 82),(R u1 Z45 1)⟩,⟨Z992,Z4832,Z7767,Z992⟩,⟨Z2179,(R Z5255 u93 93),Z2179,Z2179⟩,⟨(R Z3015 u90 90),Z5959,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z262,(R Z4095 u76 76),(R Z7175 u82 82),Z262⟩,⟨(R u26 Z1296 26),(R (R Z4918 u76 76) u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5476 u102 102),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3239 63),Z6539,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4347,(R Z7289 u82 82),(R u26 Z476 26)⟩,⟨Z1735,(R Z5036 u76 76),Z1735,Z1735⟩,⟨(R u49 Z2597 49),(R (R Z5664 u93 93) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z6755 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R Z7556 u88 88),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R (R Z5152 u78 78) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2777 u22 22),(R Z5790 u102 102),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3661,(R (R Z6896 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R Z7085 u88 88),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R Z4862 u100 100),Z7815,(R Z1045 u22 22)⟩,⟨(R Z2237 u108 108),(R Z5281 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6084 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4140 u78 78),(R (R Z7203 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1370,(R (R Z4956 u76 76) u100 100),Z1370,Z1370⟩,⟨(R (R Z2476 u40 40) u44 44),Z5500,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z6615,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4474 u93 93) u100 100),(R (R Z7372 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1787,(R Z5058 u78 78),Z1787,Z1787⟩,⟨Z2653,(R Z5689 u93 93),Z2653,Z2653⟩,⟨Z3510,(R Z6793 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4743 u76 76),Z7594,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5169 u78 78),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2849 127),(R Z5809 u102 102),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3706,(R (R Z6927 u44 44) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,(R Z4002 u93 93),(R (R Z7113 u44 44) u108 108),Z162⟩,⟨Z1135,Z4879,Z1135,Z1135⟩,⟨Z2338,Z5308,Z2338,Z2338⟩,⟨Z3106,(R Z6196 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z377 u40 40),(R Z4175 u78 78),(R Z7225 u82 82),(R Z377 u40 40)⟩,⟨Z1404,(R (R Z4990 u76 76) u126 126),Z1404,Z1404⟩,⟨(R u113 Z2528 113),(R (R Z5597 u93 93) u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R (R Z6687 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4556 u100 100) u102 102),(R (R Z7481 u44 44) u108 108),(R u15 Z621 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5093 u78 78) u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2684,(R (R Z5755 u100 100) u102 102),Z2684,Z2684⟩,⟨Z3566,Z6817,Z3566,Z3566⟩⟩,⟨⟨Z950,(R Z4763 u78 78),Z7627,Z950⟩,⟨Z2116,(R Z5185 u78 78),Z2116,Z2116⟩,⟨(R u104 Z2897 104),Z5832,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3758,Z6969,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38024 ok38024)
