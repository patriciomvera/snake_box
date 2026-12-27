import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s18104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176596) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 93463052107784) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 8117459208518689669180) (lf 46734814781461) (lf 46734814781461)) (lf 3260747)) (node (node (lf 95118293049477) (lf 891789698409218060) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 828739304229896204) (lf 131403384938639) (lf 131403384938639)) (lf 1135030266232471708) (lf 8855193839290336739344)) (node (node (lf 116558702747794) (lf 122606687518758) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104750433446215706) (lf 7785021476) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 8121147447) (lf 102265050841116)) (node (node (lf 270351) (lf 990900776048754758) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 990889780730806320) (lf 1663051) (lf 1663051)) (lf 17249018097) (lf 9297942734051098345516))) (node (node (node (lf 4630585349) (lf 1008922871206674504) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 101162049536008) (lf 57728185999369) (lf 57728185999369)) (node (lf 16577650887) (lf 6979977284) (lf 16577650887) (lf 16577650887)) (lf 3408225)) (node (node (lf 13892722831) (lf 122605479165972) (lf 13892722831) (lf 13892722831)) (node (lf 7583703085) (lf 846758097832935444) (lf 7583703085) (lf 7583703085)) (lf 942183) (lf 9664266256)) (node (node (lf 10330428900450345598996) (lf 111057050353712) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107757) (lf 108856349327396) (lf 8389107757) (lf 8389107757)) (lf 8389615675) (lf 6715389554328785485864)) (node (node (lf 1826971) (lf 120952655151184) (lf 1826971) (lf 1826971)) (node (lf 5436383245) (lf 103361878130736) (lf 5436383245) (lf 5436383245)) (lf 3440913) (lf 1080958476085690412))) (node (node (node (lf 40133852274697) (lf 122606686879752) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082649227) (lf 115456506216456) (lf 102816082649227) (lf 102816082649227)) (lf 104576584825608357357895706) (lf 3178869)) (node (node (lf 82209907429036952849072136) (lf 105014769303588) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12483715218) (lf 801722105317441556) (lf 12483715218) (lf 12483715218)) (lf 8255266891) (lf 1134992876326060056)) (node (node (lf 12550627467) (lf 105015306780722) (lf 12550627467) (lf 12550627467)) (node (lf 4094107697) (lf 828753597881057318) (lf 4094107697) (lf 4094107697)) (lf 1153060609606779068) (lf 11274879016)) (node (node (lf 794657) (lf 7785480287) (lf 794657) (lf 794657)) (node (lf 5436465169) (lf 990907372917112880) (lf 5436465169) (lf 5436465169)) (lf 3522847) (lf 131953073193006))) (node (node (node (lf 13624270987) (lf 7785406472) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 6936741460621285212172) (lf 33538124849165) (lf 33538124849165)) (lf 6241820701) (lf 16643981379)) (node (node (lf 14161191059) (lf 115461539381284) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 91266444738596) (lf 3825655849) (lf 3825655849)) (lf 1974385) (lf 1116992771199516696)) (node (node (lf 121508719730843) (lf 122608834625604) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 7305757423382114566186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958111) (lf 1116985074618269736)) (node (node (lf 30239724199943) (lf 93461307228168) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192721) (lf 846777891995222072) (lf 62128917192721) (lf 62128917192721)) (lf 3350935) (lf 113262180548666)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353804124246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 101158828245000) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045589) (lf 945859281344397372) (lf 64327672045589) (lf 64327672045589)) (lf 3457359)) (node (node (lf 774704907278172292) (lf 990868890211549196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 7748479264659274694668) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778319) (lf 94567664025616)) (node (node (lf 1237015) (lf 105014769516586) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 101159633616932) (lf 102816351084699) (lf 102816351084699)) (lf 2039929) (lf 136349911810076)) (node (node (lf 188431) (lf 122608835002438) (lf 188431) (lf 188431)) (node (lf 14631420107) (lf 101159633616944) (lf 14631420107) (lf 14631420107)) (lf 3187075) (lf 123156845821996))) (node (node (node (lf 2483200005) (lf 1080987063388209224) (lf 2483200005) (lf 2483200005)) (node (lf 12349415590) (lf 990895278289027080) (lf 12349415590) (lf 12349415590)) (node (lf 15101255893) (lf 108858631127110) (lf 15101255893) (lf 15101255893)) (lf 3514795)) (node (node (lf 13892706439) (lf 1004413777510744084) (lf 13892706439) (lf 13892706439)) (node (lf 62125695639569) (lf 81371645378580) (lf 62125695639569) (lf 62125695639569)) (lf 6912794663) (lf 136349106503696)) (node (node (lf 1946378259) (lf 120952655151152) (lf 1946378259) (lf 1946378259)) (node (lf 103916399599773) (lf 7785185316) (lf 103916399599773) (lf 103916399599773)) (lf 16980598971) (lf 8855211866882985787432)) (node (node (lf 1826959) (lf 14966128720) (lf 1826959) (lf 1826959)) (node (lf 1495245659191148556) (lf 115454224400432) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 3178773) (lf 8855364991469339918380))) (node (node (node (lf 79791760605869319544422404) (lf 105015708942344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102266125508746) (lf 6936642381429482881036) (lf 102266125508746) (lf 102266125508746)) (lf 9224371956933029675162) (lf 3424633)) (node (node (lf 9731948684) (lf 105015708942372) (lf 9731948684) (lf 9731948684)) (node (lf 65424633258023) (lf 846758098370002964) (lf 65424633258023) (lf 65424633258023)) (lf 16980517037) (lf 92363808899096)) (node (node (lf 33537051025429) (lf 105015709139000) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441222253529661472) (lf 828755793683021866) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 974959) (lf 119858042454056)) (node (node (lf 303139) (lf 76969035268104) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 846774594265645106) (lf 62128917192783) (lf 62128917192783)) (lf 3309861) (lf 1080959575597318190))) (node (node (node (lf 1155085) (lf 1004384090159480844) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 846753699786522636) (lf 103915460059277) (lf 103915460059277)) (lf 139103322218715) (lf 1008885487810838544)) (node (node (lf 14161240211) (lf 120952655151140) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 93463052107812) (lf 3825541145) (lf 3825541145)) (lf 13577380161132323012656) (lf 6346436651858344083484)) (node (node (lf 103914654638221) (lf 14965932100) (lf 103914654638221) (lf 103914654638221)) (node (lf 14362927238) (lf 846770196219133994) (lf 14362927238) (lf 14362927238)) (lf 8658067577) (lf 8855392010868080934952)) (node (node (lf 88859811084653856798556166) (lf 4563697672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 101162049634360) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3473729) (lf 136351925076026)))) (node (node (node (node (lf 1138823) (lf 131956428636256) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 5369102344) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785941) (lf 8117513251714218213436) (lf 121510330785941) (lf 121510330785941)) (lf 3342673)) (node (node (lf 1140973575) (lf 105012756643852) (lf 1140973575) (lf 1140973575)) (node (lf 3288719401) (lf 76971183210508) (lf 3288719401) (lf 3288719401)) (lf 1827023) (lf 8264916043329066860560)) (node (node (lf 14429642899) (lf 105014769909802) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 103358656905252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13872528070710259417144) (lf 1080949679992668188)) (node (node (lf 1319067) (lf 990902975072010314) (lf 1319067) (lf 1319067)) (node (lf 119860593516682) (lf 101162049536048) (lf 119860593516682) (lf 119860593516682)) (lf 3482023) (lf 819749695013699628))) (node (node (node (lf 2617319431) (lf 9298240000213807661152) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 115454224400392) (lf 32438747504683) (lf 32438747504683)) (node (lf 136354475983060) (lf 115456506396754) (lf 136354475983060) (lf 136354475983060)) (lf 3178857)) (node (node (lf 26939175854089) (lf 945860935041040404) (lf 26939175854089) (lf 26939175854089)) (node (lf 63225878470707) (lf 828743699055116308) (lf 63225878470707) (lf 63225878470707)) (lf 66528037642313) (lf 1080943082922901520)) (node (node (lf 3959644179) (lf 860288695843356722) (lf 3959644179) (lf 3959644179)) (node (lf 103916332482716) (lf 7785283620) (lf 103916332482716) (lf 103916332482716)) (lf 68727329235005) (lf 783718698971414568)) (node (node (lf 2214830097) (lf 115455701016658) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 108857020432432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3408153) (lf 9150666019036560490540))) (node (node (node (lf 2885787659) (lf 108864469516296) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350187) (lf 828739301008506892) (lf 33538393350187) (lf 33538393350187)) (lf 6510321755) (lf 3375485)) (node (node (lf 1204243) (lf 14965833764) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 891794095449096212) (lf 135802102669479) (lf 135802102669479)) (lf 7584211023) (lf 819749693805658136)) (node (node (lf 51131384569877) (lf 105015709433912) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 93463857463338) (lf 614467) (lf 614467)) (lf 2105583) (lf 138549740404776)) (node (node (lf 1315075283132653602) (lf 891789696731021320) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 7583965257) (lf 990889780731052082) (lf 7583965257) (lf 7583965257)) (lf 3375405) (lf 9298167915131978907694))) (node (node (node (lf 3020136461) (lf 860280996711710732) (lf 3020136461) (lf 3020136461)) (node (lf 103365704237196) (lf 990868890009862156) (lf 103365704237196) (lf 103365704237196)) (lf 139103322218709) (lf 6346436645261274316816)) (node (node (lf 10182981046451145187346) (lf 7785406500) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12416630952) (lf 97859890708516) (lf 12416630952) (lf 12416630952)) (lf 7852679219) (lf 9150341751067296202780)) (node (node (lf 121508719730837) (lf 12818645060) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 891806191687614506) (lf 40136939708425) (lf 40136939708425)) (lf 8658034785) (lf 9298239969427482083368)) (node (node (lf 100617059360903) (lf 6979616776) (lf 100617059360903) (lf 100617059360903)) (node (lf 981902380739747986) (lf 945857084602859576) (lf 981902380739747986) (lf 981902380739747986)) (lf 3178821) (lf 15033172040)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 97864319909896) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 103361878491196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359067)) (node (node (lf 5301985295) (lf 105013292957716) (lf 5301985295) (lf 5301985295)) (node (lf 3288703017) (lf 7748542315054057996300) (lf 3288703017) (lf 3288703017)) (lf 12987084341976450596896) (lf 8264925050528321617936)) (node (node (lf 963870385950048390) (lf 105015977410608) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 945859281344233508) (lf 4094124061) (lf 4094124061)) (lf 2056315) (lf 9150666010240467468316)) (node (node (lf 1826977) (lf 122609103339594) (lf 1826977) (lf 1826977)) (node (lf 6241738821) (lf 909830483788398640) (lf 6241738821) (lf 6241738821)) (lf 3326217) (lf 7822257251347178405932))) (node (node (node (lf 11208417415) (lf 122605478772744) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 108857020432392) (lf 58827831894059) (lf 58827831894059)) (lf 16644833494) (lf 3375473)) (node (node (lf 44533509398537) (lf 105013293416468) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 945837291111579668) (lf 102816619585683) (lf 102816619585683)) (lf 13282196226605860044840) (lf 8855446040869469945872)) (node (node (lf 12550643867) (lf 105015306485810) (lf 12550643867) (lf 12550643867)) (node (lf 138551150084252) (lf 91266444820518) (lf 138551150084252) (lf 138551150084252)) (lf 16980598973) (lf 9150368779262130241576)) (node (node (lf 270361) (lf 120953259155548) (lf 270361) (lf 270361)) (node (lf 1071978770998018190) (lf 115454224498736) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3391773) (lf 113261375242286))) (node (node (node (lf 10403029131) (lf 122609640030216) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 6789149493632830849036) (lf 33538124898317) (lf 33538124898317)) (lf 8389402717) (lf 3539325)) (node (node (lf 5570453523) (lf 111057050353700) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 91262686642212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175194319) (lf 12214255640)) (node (node (lf 86322065875085) (lf 105015977771068) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 6936777505910978658346) (lf 47834058006599) (lf 47834058006599)) (lf 2056431) (lf 927833887450136616)) (node (node (lf 1368103) (lf 81368424022024) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 97864320352306) (lf 7583965201) (lf 7583965201)) (lf 3162419) (lf 116560447045686))) (node (node (node (lf 95118293049483) (lf 860290892316508172) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328842871013425166) (lf 6936804511016068513804) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 1135030266232520916) (lf 756683907067609104)) (node (node (lf 117108525670547) (lf 860288695038050342) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 108856349163556) (lf 33539064487979) (lf 33539064487979)) (lf 1675405039932162132) (lf 783712101901647900)) (node (node (lf 8117414157133615939732) (lf 7785406532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874309) (lf 828760191729549360) (lf 57729796874309) (lf 57729796874309)) (lf 1056865) (lf 783720897994670124)) (node (node (lf 100067236438150) (lf 91264834125832) (lf 100067236438150) (lf 100067236438150)) (node (lf 1744981) (lf 990895278289092668) (lf 1744981) (lf 1744981)) (lf 3342661) (lf 123159127523406))))) (node (node (node (node (node (lf 155653) (lf 131955623329876) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 891806189405683720) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158293) (lf 891816087292264508) (lf 64327135158293) (lf 64327135158293)) (lf 3342667)) (node (node (lf 702640716170477700) (lf 909804096918732812) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 846753700323491852) (lf 855780147877691534) (lf 855780147877691534)) (lf 794719) (lf 9150341744470226436112)) (node (node (lf 116558232961156) (lf 105014769352746) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 846774590507466788) (lf 103916399648939) (lf 103916399648939)) (lf 16712130775) (lf 10469572636)) (node (node (lf 778273) (lf 108864469794886) (lf 778273) (lf 778273)) (node (lf 6107553867) (lf 97863514603568) (lf 6107553867) (lf 6107553867)) (lf 17249018081) (lf 102266124582956))) (node (node (node (lf 1409392645) (lf 1080980466318344264) (lf 1409392645) (lf 1409392645)) (node (lf 12349415590) (lf 103358656905224) (lf 12349415590) (lf 12349415590)) (node (lf 14430036119) (lf 115455700910148) (lf 14430036119) (lf 14430036119)) (lf 3440993)) (node (node (lf 11745222795) (lf 891817739512496148) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672337) (lf 81368424153108) (lf 62125695672337) (lf 62125695672337)) (lf 13060808272824844697634) (lf 116557896908816)) (node (node (lf 10330428900450345598984) (lf 6375997488) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 5369266212) (lf 8389107741) (lf 8389107741)) (lf 8255332411) (lf 774711499716657192)) (node (node (lf 1237135) (lf 122610311200848) (lf 1237135) (lf 1237135)) (node (lf 6241787917) (lf 108856349327408) (lf 6241787917) (lf 6241787917)) (lf 3457297) (lf 1116987273641525292))) (node (node (node (lf 40134926016521) (lf 105014769303560) (lf 40134926016521) (lf 40134926016521)) (node (lf 837765199746654346) (lf 120954064437256) (lf 837765199746654346) (lf 837765199746654346)) (lf 121510733439179) (lf 3277173)) (node (node (lf 82209907429036952849055752) (lf 12818186276) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 828743699860488212) (lf 1499191) (lf 1499191)) (lf 7181262891) (lf 774711497837576216)) (node (node (lf 14698111115) (lf 97864320278578) (lf 14698111115) (lf 14698111115)) (node (lf 1441184869865881632) (lf 846767996390572070) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1056891) (lf 113260972589096)) (node (node (lf 10805813393) (lf 666609712007053320) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412361) (lf 115456506216496) (lf 53331750412361) (lf 53331750412361)) (lf 3178789) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 14966226952) (lf 11476885643) (lf 11476885643)) (node (lf 11068316686594672508940) (lf 765688907835981836) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 68725718556701) (lf 774698303697911824)) (node (node (lf 12013723795) (lf 115455096930340) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 93461709930532) (lf 3825655833) (lf 3825655833)) (lf 62129454063665) (lf 116553870278680)) (node (node (lf 88521223348365) (lf 111063492804676) (lf 88521223348365) (lf 88521223348365)) (node (lf 14362984647) (lf 7453331375972059414570) (lf 14362984647) (lf 14362984647)) (lf 1958079) (lf 1134999473396187176)) (node (node (lf 56628540203047) (lf 3221520392) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553901350691461298454544) (lf 909828284765208632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3375425) (lf 116560715481146)))) (node (node (node (node (lf 1106053) (lf 123159932829786) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 103358119936008) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 990895278289190972) (lf 64327135043605) (lf 64327135043605)) (lf 3178833)) (node (node (lf 774704907479523460) (lf 1004423672578670604) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 846753702739410956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843423) (lf 774698305577123856)) (node (node (lf 3691192343) (lf 93464864358442) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 101160438923300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 66528440393833) (lf 138548935098396)) (node (node (lf 778263) (lf 111057050402890) (lf 778263) (lf 778263)) (node (lf 119860593516682) (lf 101160438923312) (lf 119860593516682) (lf 119860593516682)) (lf 3219847) (lf 131952938975276))) (node (node (node (lf 4630683653) (lf 1117024657037197384) (lf 4630683653) (lf 4630683653)) (node (lf 12349415590) (lf 103361072824328) (lf 12349415590) (lf 12349415590)) (node (lf 16711868629) (lf 990902974870585418) (lf 16711868629) (lf 16711868629)) (lf 3539297)) (node (node (lf 13892968591) (lf 105013293219860) (lf 13892968591) (lf 13892968591)) (node (lf 7583703057) (lf 765693303735009300) (lf 7583703057) (lf 7583703057)) (lf 66527500755017) (lf 927820693310603280)) (node (node (lf 1946378251) (lf 12818645040) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021037) (lf 108857020432420) (lf 139100906021037) (lf 139100906021037)) (lf 16846119099) (lf 9150359772062875484200)) (node (node (lf 8191210140627507527822) (lf 12818743376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 120952453627952) (lf 1695823) (lf 1695823)) (lf 3277077) (lf 9298086849239174463532))) (node (node (node (lf 79791760605869320014209030) (lf 12818350088) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102266259726474) (lf 747674506507878412) (lf 102266259726474) (lf 102266259726474)) (lf 9224371956933029609626) (lf 3449251)) (node (node (lf 87970662170764) (lf 105015977410596) (lf 87970662170764) (lf 87970662170764)) (node (lf 11437512781245968597014) (lf 81369229721620) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 2072749) (lf 954855485616750616)) (node (node (lf 33537319477269) (lf 945860937456959544) (lf 33537319477269) (lf 33537319477269)) (node (lf 1441222253261226016) (lf 846770192460939306) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 14093889000144529899614) (lf 123156577386536)) (node (node (lf 319523) (lf 828739301008310280) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 97864320057394) (lf 53331750412305) (lf 53331750412305)) (lf 3326245) (lf 1116988373153153070))) (node (node (node (lf 24740957921293) (lf 105012755988492) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992683) (lf 76970377740300) (lf 12684992683) (lf 12684992683)) (lf 123709890977949) (lf 85771570872336)) (node (node (lf 14161436819) (lf 12818645028) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 891806189405683748) (lf 8120639529) (lf 8120639529)) (lf 13577380161131920359472) (lf 92369446043676)) (node (node (lf 121506840682637) (lf 122609640030276) (lf 121506840682637) (lf 121506840682637)) (node (lf 117661570228358) (lf 891806189405896746) (lf 117661570228358) (lf 117661570228358)) (lf 8658067569) (lf 9150539916047970631720)) (node (node (lf 100617059377319) (lf 108856349065224) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 101162854940728) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3506497) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 120952453464072) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832803989) (lf 945859282820808764) (lf 14832803989) (lf 14832803989)) (lf 3162451)) (node (node (lf 3154255887) (lf 76973599350796) (lf 3154255887) (lf 3154255887)) (node (lf 3288719377) (lf 76972793823244) (lf 3288719377) (lf 3288719377)) (lf 12986944728738600452128) (lf 8855211853688846254096)) (node (node (lf 12282159239) (lf 93466273767466) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 891816085010481188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16712130745) (lf 1116978477548503068)) (node (node (lf 1319063) (lf 1004423676739420234) (lf 1319063) (lf 1319063)) (node (lf 5436432453) (lf 101162854842416) (lf 5436432453) (lf 5436432453)) (lf 3178761) (lf 7822239236948668891180))) (node (node (node (lf 4764803079) (lf 12818743391) (lf 4764803079) (lf 4764803079)) (node (lf 32438613270539) (lf 120952453627912) (lf 32438613270539) (lf 32438613270539)) (lf 15034138836) (lf 3211625)) (node (node (lf 26939175837705) (lf 945837291984273428) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225878437907) (lf 846758097833033748) (lf 63225878437907) (lf 63225878437907)) (lf 66528037642281) (lf 1116971880478736400)) (node (node (lf 6107389979) (lf 860290894866645042) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198956) (lf 115456506216484) (lf 138551150198956) (lf 138551150198956)) (lf 14020102025499227422780) (lf 7600842277067709333544)) (node (node (lf 270365) (lf 115461539659858) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 108858631045168) (lf 113813078204559) (lf 113813078204559)) (lf 3424537) (lf 100067235512366))) (node (node (node (lf 5033271307) (lf 122608834625544) (lf 5033271307) (lf 5033271307)) (node (lf 26941055131661) (lf 846753699786424332) (lf 26941055131661) (lf 26941055131661)) (lf 8389369947) (lf 3391869)) (node (node (lf 1543675923) (lf 108864469516324) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 81371645739028) (lf 135801968418983) (lf 135801968418983)) (lf 7584210991) (lf 94562832187416)) (node (node (lf 85837127663781805736280084) (lf 105015977476156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 990885382684278826) (lf 680003) (lf 680003)) (lf 2105567) (lf 9150404808059149271080)) (node (node (lf 10773096719422698307588) (lf 76971182751752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416017) (lf 97864320155698) (lf 5436416017) (lf 5436416017)) (lf 3391789) (lf 9298239972726016966702))) (node (node (node (lf 80999653353768227677749252) (lf 765688908842614796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 76972793659404) (lf 1433647) (lf 1433647)) (lf 123709890928797) (lf 6420223621556246741008)) (node (node (lf 10182981044251920580612) (lf 14966226980) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136351858475176) (lf 101158828245028) (lf 136351858475176) (lf 136351858475176)) (lf 7718199347) (lf 6420241642551826022428)) (node (node (lf 121508719730829) (lf 6980100164) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729796874311) (lf 945849385739747370) (lf 57729796874311) (lf 57729796874311)) (lf 1056889) (lf 9298275998224501112872)) (node (node (lf 100067236446375) (lf 91262686642184) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661972979858) (lf 891816085010546748) (lf 117661972979858) (lf 117661972979858)) (lf 3195205) (lf 16107044936)))) (node (node (node (node (lf 872488965) (lf 7822257256844736544822) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 846777889042399240) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430134471) (lf 108857020432452) (lf 14430134471) (lf 14430134471)) (lf 3490139)) (node (node (lf 9731956875) (lf 860285395295158292) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 909804098328018956) (lf 26941055115281) (lf 26941055115281)) (lf 17248821469) (lf 8855220860888101011472)) (node (node (lf 31337759285257) (lf 12818350128) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 990895278289027108) (lf 8389107771) (lf 8389107771)) (lf 8389615731) (lf 9298239962830412316700)) (node (node (lf 1269911) (lf 111063493148746) (lf 1269911) (lf 1269911)) (node (lf 5033730061) (lf 103359462211632) (lf 5033730061) (lf 5033730061)) (lf 3293453) (lf 927836086473392172))) (node (node (node (lf 13355901063) (lf 12818087944) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 108858631045128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16644833492) (lf 3457393)) (node (node (lf 82208726765350394861289480) (lf 105013293514772) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 102266796662930) (lf 990873288056373268) (lf 102266796662930) (lf 102266796662930)) (lf 13282160193960348811304) (lf 9150666003643397701648)) (node (node (lf 14698127515) (lf 945860937054306354) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 801732000922091558) (lf 1564859) (lf 1564859)) (lf 17249050845) (lf 9297942731852075089960)) (node (node (lf 6509830169) (lf 120959097798748) (lf 6509830169) (lf 6509830169)) (node (lf 5436465225) (lf 120952453726256) (lf 5436465225) (lf 5436465225)) (lf 3440925) (lf 116559910174766))) (node (node (node (lf 11476770955) (lf 12818645000) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 747674510937079820) (lf 33538393350181) (lf 33538393350181)) (lf 6510321693) (lf 3359103)) (node (node (lf 10134659219) (lf 12818448420) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 828753594659684388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175194287) (lf 589848)) (node (node (lf 103914386186389) (lf 105015977869372) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630151012359) (lf 6936804527508742930474) (lf 56630151012359) (lf 56630151012359)) (lf 2056383) (lf 954855485617012776)) (node (node (lf 30239724216359) (lf 945837291111350280) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192777) (lf 846777889579302968) (lf 62128917192777) (lf 62128917192777)) (lf 3522871) (lf 136351656640566))) (node (node (node (lf 86321394720901) (lf 846753702135431180) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 828739301813977100) (lf 96218744414351) (lf 96218744414351)) (lf 1008927827197329564) (lf 7600815242275805528080)) (node (node (lf 117108525670533) (lf 122606687125542) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 5369102372) (lf 32439015923739) (lf 32439015923739)) (lf 1675407238955417684) (lf 8264925057125391384604)) (node (node (lf 8117414157133615939724) (lf 108858027147334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120437257) (lf 846774590507466800) (lf 44535120437257) (lf 44535120437257)) (lf 17249050873) (lf 7822203208151649861676)) (node (node (lf 1384489) (lf 91266444738568) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 103361072889916) (lf 51132995625029) (lf 51132995625029)) (lf 3162439) (lf 131955220676686))))) (node (node (node (node (node (lf 286725) (lf 136353669906516) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 93465468026888) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327672045637) (lf 909830485801779260) (lf 64327672045637) (lf 64327672045637)) (lf 3391821)) (node (node (lf 774698310208405636) (lf 76972189941772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 7305757406889440149516) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778331) (lf 9297915697060171284496)) (node (node (lf 954848892909928580) (lf 860285396771553322) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 97864319909924) (lf 103916399583387) (lf 103916399583387)) (lf 16712130743) (lf 116558702215196)) (node (node (lf 221207) (lf 108864469893190) (lf 221207) (lf 221207)) (node (lf 7181295691) (lf 97864319909936) (lf 7181295691) (lf 7181295691)) (lf 17248952545) (lf 11543314476))) (node (node (node (lf 2483134469) (lf 1117009263874179144) (lf 2483134469) (lf 2483134469)) (node (lf 12349415590) (lf 891816085010481160) (lf 12349415590) (lf 12349415590)) (node (lf 16577650839) (lf 7785480260) (lf 16577650839) (lf 16577650839)) (lf 3473761)) (node (node (lf 13892706443) (lf 909832138022010900) (lf 13892706443) (lf 13892706443)) (node (lf 3288670225) (lf 81369229459476) (lf 3288670225) (lf 3288670225)) (lf 7047274567) (lf 123154966773776)) (node (node (lf 10330428900450345582600) (lf 115455096930352) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570745373) (lf 115454224400420) (lf 68723570745373) (lf 68723570745373)) (lf 8255135803) (lf 7600833269868454576168)) (node (node (lf 1564823) (lf 12818645072) (lf 1564823) (lf 1564823)) (node (lf 6241689613) (lf 111055641018416) (lf 6241689613) (lf 6241689613)) (lf 3490065) (lf 1135001672419442732))) (node (node (node (lf 40134926082057) (lf 12818186248) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266259734699) (lf 666609713080860684) (lf 102266259734699) (lf 102266259734699)) (lf 138003542139083) (lf 3309941)) (node (node (lf 87970662170764) (lf 105015306240036) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772796967) (lf 7748461254658811691028) (lf 31339772796967) (lf 31339772796967)) (lf 2072817) (lf 11274616856)) (node (node (lf 14698373275) (lf 860290895269298232) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253529727024) (lf 91266445082662) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 1056879) (lf 116559507521576)) (node (node (lf 15100813469) (lf 76968229961736) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434569) (lf 120953259130928) (lf 62127843434569) (lf 62127843434569)) (lf 3195173) (lf 7822239238048180518958))) (node (node (node (lf 13624369291) (lf 860268902083624972) (lf 13624369291) (lf 13624369291)) (node (lf 11068316684945203691532) (lf 801717702841729036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8389369885) (lf 79169669234704)) (node (node (lf 14161207443) (lf 122609640030244) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 828755793682972708) (lf 8120639543) (lf 8120639543)) (lf 13577380161132323209264) (lf 131948912115736)) (node (node (lf 103914654638229) (lf 122609103093828) (lf 103914654638229) (lf 103914654638229)) (node (lf 117661570228358) (lf 846770193803214890) (lf 117661570228358) (lf 117661570228358)) (lf 9445859000902036996286) (lf 8265069178910537269288)) (node (node (lf 88858040197222780681601030) (lf 101158828146696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 101160439021624) (lf 1728595) (lf 1728595)) (lf 3408193) (lf 119859250413626)))) (node (node (node (node (lf 1138821) (lf 136354072559706) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 4563795976) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832804051) (lf 103361072988220) (lf 14832804051) (lf 14832804051)) (lf 3211601)) (node (node (lf 1171471) (lf 105012756545548) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 846753703544717324) (lf 3288719405) (lf 3288719405)) (lf 1827035) (lf 7600833256674315042832)) (node (node (lf 5838675991) (lf 990885382885965866) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 990893079265738788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 70926621122665) (lf 9297978754052024352796)) (node (node (lf 778255) (lf 122609103142986) (lf 778255) (lf 778255)) (node (lf 13826089098) (lf 945857082320945200) (lf 13826089098) (lf 13826089098)) (lf 3285391) (lf 136350985551916))) (node (node (node (lf 4630814725) (lf 8855446074954330406990) (lf 4630814725) (lf 4630814725)) (node (lf 1507497) (lf 108856349327368) (lf 1507497) (lf 1507497)) (node (lf 16711950551) (lf 990907372917112912) (lf 16711950551) (lf 16711950551)) (lf 3162467)) (node (node (lf 7600842263877932630150) (lf 81370236452884) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 6936741465019331723284) (lf 1466419) (lf 1466419)) (lf 66527500754985) (lf 954842291477479440)) (node (node (lf 3959660571) (lf 12818743344) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 108858631045156) (lf 139100906021021) (lf 139100906021021)) (lf 2072701) (lf 9297933724652820332584)) (node (node (lf 1318945) (lf 7785406544) (lf 1318945) (lf 1318945)) (node (lf 44535523139655) (lf 6979878960) (lf 44535523139655) (lf 44535523139655)) (lf 3293461) (lf 8265123224305089069100))) (node (node (node (lf 79791760605869320014209028) (lf 6375899144) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 765688905285795852) (lf 1417261) (lf 1417261)) (lf 9224371956382669815962) (lf 3187075)) (node (node (lf 10738606222) (lf 12818350116) (lf 10738606222) (lf 10738606222)) (node (lf 101717107957927) (lf 81370840334356) (lf 101717107957927) (lf 101717107957927)) (lf 16913399980) (lf 1116985074618007576)) (node (node (lf 33537050976269) (lf 990896933730746424) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 93463052156970) (lf 565315) (lf 565315)) (lf 2105595) (lf 131952670539816)) (node (node (lf 352291) (lf 846753699786227720) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 891810590539431986) (lf 62127843434513) (lf 62127843434513)) (lf 3162407) (lf 1135002771931070510))) (node (node (node (lf 1946296333) (lf 76972189581324) (lf 1946296333) (lf 1946296333)) (node (lf 11611234445) (lf 909804095509233676) (lf 11611234445) (lf 11611234445)) (lf 121510733455517) (lf 702640711539064848)) (node (node (lf 1220629) (lf 6980100132) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 93463857414180) (lf 8120639513) (lf 8120639513)) (lf 17181843694) (lf 756690504137375772)) (node (node (lf 103914386137229) (lf 120959097602116) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 93463857627178) (lf 44535120453701) (lf 44535120453701)) (lf 8658067553) (lf 8855446054063609479208)) (node (node (lf 96218610196615) (lf 5369004040) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 909828285167910968) (lf 120410953392339) (lf 120410953392339)) (lf 3522881) (lf 13825065032)))) (node (node (node (node (lf 1204363) (lf 138553498501216) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 6979715080) (lf 31338833158153) (lf 31338833158153)) (node (lf 120960574963860) (lf 990895279094595644) (lf 120960574963860) (lf 120960574963860)) (lf 3277139)) (node (node (lf 5301739535) (lf 105013292859412) (lf 5301739535) (lf 5301739535)) (node (lf 7583703087) (lf 891789699013197836) (lf 7583703087) (lf 7583703087)) (lf 12987084341976450695200) (lf 95667175669776)) (node (node (lf 14429642887) (lf 105015306240048) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 909830483788398628) (lf 1548349) (lf 1548349)) (lf 17249018041) (lf 1134992876326420508)) (node (node (lf 1319055) (lf 111063493050442) (lf 1319055) (lf 1319055)) (node (lf 6241787979) (lf 103358656905264) (lf 6241787979) (lf 6241787979)) (lf 3211529) (lf 9150404810258172526636))) (node (node (node (lf 11208351879) (lf 105012755791880) (lf 11208351879) (lf 11208351879)) (node (lf 58827831877675) (lf 6979878920) (lf 58827831877675) (lf 58827831877675)) (lf 136354475983060) (lf 3309929)) (node (node (lf 44531361882121) (lf 990896931314827284) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 81368424251412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 62129453998121) (lf 1134986279256653840)) (node (node (lf 10537361555) (lf 105015306387506) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198940) (lf 828753594659766310) (lf 138551150198940) (lf 138551150198940)) (lf 14020102025498824769596) (lf 8264925063722461151272)) (node (node (lf 6509830173) (lf 115456506323026) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 111056043720752) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3490073) (lf 102266258800686))) (node (node (node (lf 5033517067) (lf 122609103093768) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898341) (lf 76971182948364) (lf 33538124898341) (lf 33538124898341)) (lf 6241869853) (lf 3416479)) (node (node (lf 3422724115) (lf 122608834625572) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 945837292588253204) (lf 135801968320663) (lf 135801968320663)) (lf 7449960527) (lf 1116987273641295896)) (node (node (lf 85837127663781805736280076) (lf 103360469008444) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 93465468076074) (lf 5704851525) (lf 5704851525)) (lf 2105535) (lf 837761894499958824)) (node (node (lf 1315073083908046852) (lf 76972793364488) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7584096337) (lf 945853786067976242) (lf 7584096337) (lf 7584096337)) (lf 3457325) (lf 102266795671606))) (node (node (node (lf 86321394720907) (lf 105012756086796) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349415) (lf 76973598965772) (lf 26941189349415) (lf 26941189349415)) (lf 139103322218653) (lf 92368640737296)) (node (node (lf 10182981046450943836164) (lf 105014500917286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16644513974) (lf 103358119936036) (lf 16644513974) (lf 16644513974)) (lf 68727597867093) (lf 94568469331996)) (node (node (lf 6936696433977169445004) (lf 14966128708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453641) (lf 990885382684540970) (lf 44535120453641) (lf 44535120453641)) (lf 8657969249) (lf 95669054717996)) (node (node (lf 95668787273862) (lf 828753594659684360) (lf 95668787273862) (lf 95668787273862)) (node (lf 119860996235410) (lf 909830483788464188) (lf 119860996235410) (lf 119860996235410)) (lf 3260741) (lf 16643981384)))) (node (node (node (node (lf 1409359877) (lf 954876376337989704) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 101159633616904) (lf 57728186064937) (lf 57728186064937)) (node (lf 16577650899) (lf 108858631045188) (lf 16577650899) (lf 16577650899)) (lf 3318163)) (node (node (lf 9731956871) (lf 860290892853379092) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672361) (lf 76972793921548) (lf 62125695672361) (lf 62125695672361)) (lf 1153045214564941984) (lf 9297942718657935556624)) (node (node (lf 84626873552489231146975240) (lf 6375899184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 103361072824356) (lf 68723570860061) (lf 68723570860061)) (lf 8389615723) (lf 6420241649148895789096)) (node (node (lf 1269903) (lf 111058459811914) (lf 1269903) (lf 1269903)) (node (lf 6241738765) (lf 990895278289027120) (lf 6241738765) (lf 6241738765)) (lf 3375377) (lf 954857684640268332))) (node (node (node (lf 13356032135) (lf 6375637000) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 6979977224) (lf 102816082665643) (lf 102816082665643)) (lf 1794139) (lf 3482023)) (node (node (lf 82209907429028706310520840) (lf 81371645861908) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12483739827) (lf 81371645476884) (lf 12483739827) (lf 12483739827)) (lf 13282196222757367775272) (lf 9298239956233342550032)) (node (node (lf 12550627475) (lf 990896933328093234) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 828753595465138214) (lf 1564855) (lf 1564855)) (lf 17249050813) (lf 100066832859176)) (node (node (lf 270353) (lf 120954064461916) (lf 270353) (lf 270353)) (node (lf 6510223439) (lf 6979977264) (lf 6510223439) (lf 6510223439)) (lf 3490077) (lf 117659421818926))) (node (node (node (lf 13624254603) (lf 6980100104) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 765688905688498188) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057693) (lf 3383707)) (node (node (lf 10403094675) (lf 6375997476) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 846767993437601828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714415) (lf 14227767320)) (node (node (lf 103914386186381) (lf 103361878417468) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 828755795293700138) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2023663) (lf 1008898681950765096)) (node (node (lf 30239321546759) (lf 81371645247496) (lf 30239321546759) (lf 30239321546759)) (node (lf 53331750363153) (lf 7453331383668640809016) (lf 53331750363153) (lf 53331750363153)) (lf 3359035) (lf 138550679928886))) (node (node (node (lf 95117487743109) (lf 105012756250636) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971431) (lf 7453313345080875483148) (lf 131403384971431) (lf 131403384971431)) (lf 1135030266232520860) (lf 7822176171160722800656)) (node (node (lf 85771907383428) (lf 1004418176765280294) (lf 85771907383428) (lf 85771907383428)) (node (lf 11584825526706189451290) (lf 120952453464100) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1675407239156768852) (lf 9297942725255005323292)) (node (node (lf 8117414155484147122316) (lf 945864786217418822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 97861098684464) (lf 57729259970569) (lf 57729259970569)) (lf 17249050865) (lf 8264925065921484406828)) (node (node (lf 26940786663461) (lf 93461709930504) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327672045651) (lf 103361878196284) (lf 64327672045651) (lf 64327672045651)) (lf 3342663) (lf 136353267253326))))) (node (node (node (node (node (lf 155655) (lf 138552693194836) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 97859890708488) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132995510293) (lf 909830486607085628) (lf 51132995510293) (lf 51132995510293)) (lf 3359055)) (node (node (lf 774704907479523466) (lf 945832893937762316) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 846753701128798220) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778327) (lf 6420241635954756255760)) (node (node (lf 116558702747780) (lf 860290894329774122) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393259) (lf 846777889042399268) (lf 138001394393259) (lf 138001394393259)) (lf 16577650871) (lf 123155772080156)) (node (node (lf 221199) (lf 108859436556358) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 846777889042399280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162371) (lf 116559775957036))) (node (node (node (lf 4630618117) (lf 1135023662652096584) (lf 4630618117) (lf 4630618117)) (node (lf 1384614) (lf 103359462211592) (lf 1384614) (lf 1384614)) (node (lf 9076798001593970114710) (lf 909835981749305414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490145)) (node (node (lf 11745222791) (lf 909808494965243924) (lf 11745222791) (lf 11745222791)) (node (lf 7583703081) (lf 945837291111481364) (lf 7583703081) (lf 7583703081)) (lf 7047274535) (lf 131951059927056)) (node (node (lf 1269787) (lf 120959097602096) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227884572) (lf 6979878948) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 16980599003) (lf 8264916056523206393896)) (node (node (lf 1564815) (lf 6980100176) (lf 1564815) (lf 1564815)) (node (lf 1495245659191197708) (lf 5369266224) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 3522833) (lf 8265069181109560524844))) (node (node (node (lf 79791760605864921497911300) (lf 14965669896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95669055742090) (lf 666609713886167052) (lf 95669055742090) (lf 95669055742090)) (lf 8191345281055680184474) (lf 3342709)) (node (node (lf 87970662170764) (lf 122607492284452) (lf 87970662170764) (lf 87970662170764)) (node (lf 30239992635415) (lf 828743703081713684) (lf 30239992635415) (lf 30239992635415)) (lf 1974445) (lf 819747494782369816)) (node (node (lf 1286173) (lf 105015709040696) (lf 1286173) (lf 1286173)) (node (lf 1441222253529727008) (lf 801734195516145706) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 1007727) (lf 117659019165736)) (node (node (lf 15100813457) (lf 747674506507681800) (lf 15100813457) (lf 15100813457)) (node (lf 44535523123217) (lf 120954064437296) (lf 44535523123217) (lf 44535523123217)) (lf 3260709) (lf 7822257252446690033710))) (node (node (node (lf 13624500363) (lf 666609717040283660) (lf 13624500363) (lf 13624500363)) (node (lf 11068316686594672459788) (lf 828739301008605196) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 123709890978005) (lf 954842291477086224)) (node (node (lf 12013756563) (lf 120959097602084) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 846770192460890148) (lf 66524279136281) (lf 66524279136281)) (lf 13577312605488242360368) (lf 136347495497752)) (node (node (lf 121506840682645) (lf 6375997508) (lf 121506840682645) (lf 121506840682645)) (node (lf 13826056326) (lf 846770195413827626) (lf 13826056326) (lf 13826056326)) (lf 2105473) (lf 8855364989270316662824)) (node (node (lf 88859811120685952419553314) (lf 103358119837704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 945857082321043512) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3440961) (lf 123157785346106)))) (node (node (node (node (lf 1204357) (lf 138553095848026) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 111055640854536) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916693) (lf 103361878294588) (lf 14295916693) (lf 14295916693)) (lf 3293521)) (node (node (lf 1140973579) (lf 76972794044428) (lf 1140973579) (lf 1140973579)) (node (lf 26941189365777) (lf 891789696731480076) (lf 26941189365777) (lf 26941189365777)) (lf 1827031) (lf 7822194185559232315408)) (node (node (lf 12282159251) (lf 105014769811498) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 101162049536036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66528306077753) (lf 837755297430192156)) (node (node (lf 10551960966120767406094) (lf 945866978798223434) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 14631395466) (lf 990893079265738800) (lf 14631395466) (lf 14631395466)) (lf 3293443) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 9150666041026793046100) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 5369266184) (lf 1400875) (lf 1400875)) (node (lf 16711950549) (lf 120954064437328) (lf 16711950549) (lf 16711950549)) (lf 3309923)) (node (node (lf 1187857) (lf 122605479264276) (lf 1187857) (lf 1187857)) (node (lf 32439284424723) (lf 801722100888240148) (lf 32439284424723) (lf 32439284424723)) (lf 57731273269289) (lf 1008885487811231760)) (node (node (lf 6107144219) (lf 7785406512) (lf 6107144219) (lf 6107144219)) (node (lf 139100905906333) (lf 6979977252) (lf 139100905906333) (lf 139100905906333)) (lf 70926889558077) (lf 95668786282536)) (node (node (lf 2214830105) (lf 990907373118521426) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 7785185328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3326229) (lf 8855446056262632734764))) (node (node (node (lf 1138699) (lf 14965833736) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 76969035464716) (lf 26941055131685) (lf 26941055131685)) (lf 1810525) (lf 3219847)) (node (node (lf 10738606220) (lf 6375899172) (lf 10738606220) (lf 10738606220)) (node (lf 101717107859607) (lf 81371645640724) (lf 101717107859607) (lf 101717107859607)) (lf 1957999) (lf 11543085080)) (node (node (lf 51129237020685) (lf 105015709335608) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 891806189405732906) (lf 581699) (lf 581699)) (lf 2105591) (lf 136350717116456)) (node (node (lf 417827) (lf 76970377445384) (lf 417827) (lf 417827)) (node (lf 6510223433) (lf 909824989048946738) (lf 6510223433) (lf 6510223433)) (lf 3162411) (lf 8855446057362144362542))) (node (node (node (lf 3020038157) (lf 122604942032908) (lf 3020038157) (lf 3020038157)) (node (lf 12684992653) (lf 76971183046668) (lf 12684992653) (lf 12684992653)) (lf 139103053766813) (lf 7822122127965194256400)) (node (node (lf 46731190542357) (lf 12818743332) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 93465468026916) (lf 136901614297257) (lf 136901614297257)) (lf 7852679251) (lf 8855193845887406506012)) (node (node (lf 121506572181645) (lf 122610311200836) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 93465468239914) (lf 57729259987013) (lf 57729259987013)) (lf 1056893) (lf 9150666016837537234984)) (node (node (lf 100616656707719) (lf 120952453365768) (lf 100616656707719) (lf 100616656707719)) (node (lf 119861130461395) (lf 101162049732664) (lf 119861130461395) (lf 119861130461395)) (lf 3547567) (lf 14227767368)))) (node (node (node (node (lf 80273610948740) (lf 136355548954736) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999397) (lf 7785021448) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 990895279899902012) (lf 1761367) (lf 1761367)) (lf 3473751)) (node (node (lf 3154239499) (lf 860280997248581652) (lf 3154239499) (lf 3154239499)) (node (lf 62125695688721) (lf 891789699818504204) (lf 62125695688721) (lf 62125695688721)) (lf 106390194929471084095471648) (lf 783705504831881232)) (node (node (lf 14429905047) (lf 105015708942384) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 103359462211620) (lf 4094124077) (lf 4094124077)) (lf 140754200477880) (lf 8855446047466539712540)) (node (node (lf 1564833) (lf 111057654505546) (lf 1564833) (lf 1564833)) (node (lf 5436432397) (lf 891816085010481200) (lf 5436432397) (lf 5436432397)) (lf 3293449) (lf 837764093523214380))) (node (node (node (lf 13355835527) (lf 122604941836296) (lf 13355835527) (lf 13355835527)) (node (lf 32438747488267) (lf 7785185288) (lf 32438747488267) (lf 32438747488267)) (lf 16644751572) (lf 3285391)) (node (node (lf 44533509398541) (lf 990873288258060308) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920815357025861650) (lf 81369229557780) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 66527500509225) (lf 8265069165716397735952)) (node (node (lf 10537361547) (lf 1004411580500721714) (lf 10537361547) (lf 10537361547)) (node (lf 1135011022429847708) (lf 846767993437683750) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16980599005) (lf 8855220874082240544808)) (node (node (lf 2214797329) (lf 120959097700444) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 990902974870536240) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3375389) (lf 11677532206))) (node (node (node (lf 9597722763) (lf 6375997448) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 76972793561100) (lf 24741897609229) (lf 24741897609229)) (lf 6510321749) (lf 3506557)) (node (node (lf 5570207763) (lf 111063492804644) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 81371645935636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731119) (lf 11677319192)) (node (node (lf 85837127663781805736230924) (lf 990896933999181884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953868501719538221060) (lf 93466273382442) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056439) (lf 8855274917277769089064)) (node (node (lf 1315075282931302404) (lf 81366276538376) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6510223377) (lf 990889782341763122) (lf 6510223377) (lf 6510223377)) (lf 3359023) (lf 12214403126))) (node (node (node (lf 95117487743115) (lf 860285394758287372) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328842871013457934) (lf 801717707270930444) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 139103053717661) (lf 6862945479326081286160)) (node (node (lf 10182981046451145187332) (lf 1004400584578973734) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16644513960) (lf 4563796004) (lf 16644513960) (lf 16644513960)) (lf 1675407239156768882) (lf 774704902646890524)) (node (node (lf 8117288054694580748428) (lf 12818743364) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 93466273644586) (lf 57729259986953) (lf 57729259986953)) (lf 1056881) (lf 6862972516317008347180)) (node (node (lf 100066833784966) (lf 846767993437601800) (lf 100066833784966) (lf 100066833784966)) (node (lf 119861130453138) (lf 103359462277180) (lf 119861130453138) (lf 119861130453138)) (lf 3293509) (lf 16912449608)))) (node (node (node (node (lf 2483101701) (lf 1008919572671742024) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 101160438923272) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134423) (lf 120952453726276) (lf 14430134423) (lf 14430134423)) (lf 3375457)) (node (node (lf 11745239183) (lf 105013293121556) (lf 11745239183) (lf 11745239183)) (node (lf 3288702993) (lf 81367081975828) (lf 3288702993) (lf 3288702993)) (lf 876647) (lf 102264245534736)) (node (node (lf 10330320810210796666888) (lf 111063492804656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094009373) (lf 103361878130724) (lf 4094009373) (lf 4094009373)) (lf 8389615707) (lf 94569274638376)) (node (node (lf 1564827) (lf 115455096930384) (lf 1564827) (lf 1564827)) (node (lf 6241787973) (lf 103361072824368) (lf 6241787973) (lf 6241787973)) (lf 3408145) (lf 1008900880974020652))) (node (node (node (lf 22541666230281) (lf 14965571592) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664843) (lf 990907372917112840) (lf 96218878664843) (lf 96218878664843)) (lf 104576584825608357357961242) (lf 3539313)) (node (node (lf 82209907429036952849072140) (lf 122606686879780) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12215279762) (lf 7748434233061047418900) (lf 12215279762) (lf 12215279762)) (lf 13282196226605859799080) (lf 1008892084880637976)) (node (node (lf 14698111123) (lf 105015306682418) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 828753596270444582) (lf 1564847) (lf 1564847)) (lf 16980353213) (lf 102265856147496)) (node (node (lf 6509830161) (lf 12818743400) (lf 6509830161) (lf 6509830161)) (node (lf 7583965263) (lf 7785283632) (lf 7583965263) (lf 7583965263)) (lf 3522845) (lf 123156980039726))) (node (node (node (lf 11476787339) (lf 12818743304) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 6789167508031340363788) (lf 33538393350157) (lf 33538393350157)) (lf 8389369941) (lf 16643981347)) (node (node (lf 12013707411) (lf 14965932068) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 91264834125860) (lf 1515577) (lf 1515577)) (lf 131957436039342) (lf 16643981336)) (node (node (lf 121506572230797) (lf 108864469516356) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 846770192997908522) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023615) (lf 1080956277062434856)) (node (node (lf 56628540153895) (lf 91262015537160) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843385361) (lf 846777890384609336) (lf 62127843385361) (lf 62127843385361)) (lf 3277117) (lf 12482838586))) (node (node (node (lf 95118293082253) (lf 122604942295052) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 828739302619283468) (lf 131403384971407) (lf 131403384971407)) (lf 1135028616763703452) (lf 8264898028930557345808)) (node (node (lf 954848892909928580) (lf 91267250511910) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446281242) (lf 6979715108) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8121147479) (lf 100066027552796)) (node (node (lf 8117414157133615890572) (lf 1004418178912763974) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874249) (lf 97861903990832) (lf 57729796874249) (lf 57729796874249)) (lf 17249050849) (lf 8855220876281263800364)) (node (node (lf 31338833174565) (lf 846770192460890120) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158341) (lf 891816085681651772) (lf 64327135158341) (lf 64327135158341)) (lf 3162443) (lf 119860995244116))))))
set_option maxRecDepth 524288 in
private def p18104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113c0c4c1c70939049638486df0fea04943a780450cb627bc36686de824b071c3a780450cb60c54174849d035e11c42348805101a03bc097812502a616e42d8411f8312047a366c6a90e1206bc18a8469101a01b409781550b72179417482a50685196e36688191982196a2dac5b50bd53306366844f197632fe0e2849c8d9b1b7c40c874f062a1b34409856d0376125431585ed05d230ca366c74f0dbe32ec40c831505ee15bc17481b91916179431686cc997b0a9414886a9191a1f0a30dc61b01821f0c0468095047a0a1c26e87fc99770bdc3fa874f0dbe011419c833505d2282465cc2a7054a0a4440b86a90f8632de04f823d195f136c1434c8f89ba0a1a63bcc850f8509e626b827898d318542fa4c678a6618b43104c3f841a2bfa586c62d0a65275e2f5862719491b3640c8315161a11ac406851f0a65163e004858e8b4f02fc27485a70c7d1b1e26c83b88cbb1364276465b88b2204a32ac3ff1569194e26d82848c9f03ac160464d805e275a140c33f0501190e00f8c668c7b0cec657463b8042323a31bc6c70d99176626185d88c67121463b4629869e18ca0ebc02903ad18760158c68847715ec2a041cd839a08ea1c3c351070d186e0de8c3e892f120c24b435d869e0d721b0c34f06c1079e0e581e683d3072c0f441e5839607920eac1c903a907460e481d08bdf07240eb42b7839e0ada1afc34f06bd0f9e1a983e687d30d4c1f44441890a11021d7c489075d063e2f7818e8bdb17bc2f645db8bde176a2d3c5ef0b4d16f631485bc8bc318a430d45a58c5216922dac6290b69172e2f085ca8b3317842cc40098c3a0022307c61d0c1d166e30e859a8c5f18f431d46098c7a18222eac63d0ba918b632a86528c0b195430245d38caa174a2a5c65d0a95186632e86188c0f197430345dd8cba1772309c6370c85177e31b85de8c1b193c30644a38c9a128a2c3c64d0b0d170632686128a97196c2a544a38c5a128a2c7c62f0945063e2e0818e8013163c00445878b0e002221fc485087d10662438418876312241d843eb86a60faa24ac4830929124e2418492994b07046524107891a041a64cc33b193132260df8c8898db15e46364c4f867e313a620c46f18810a1619f828485170cfc14543b589220ed21dcc49107710b5e19e82d685b70cf416d42dd867a0b72189c33b06250c3619d830c86170cec1854427891e109a16cc33d05b11136246844c889312342244447891a111a225c48d08951276245849c98af0cf462b4cb589b613b22d4c0d5056a16a407a464b819a00d40fa46238c4616ce32585b2996703840824cb1806a06aa657c23d061532b627c83570bee1912655c413020132a62d686448503159414081aa86d700f41b54ca7814e028c00b4357869a0d5a652c4830af21252651c52708de1502611c33f013e313a3a9c40b0806308a2dfc5ef0b7d1b860e087528933120c24c46498c961922363c2eb05da0b9436346cd8dc21b325e1cbaf157a10045e14753890615e424a8c6f06910c3e19d830e8dc30ba417187528d9b1b8417086cc994303841fa4c9f891e122c21a4c9d891a123c1f742b5839e0ad264dc0e107e53266294830e8bff18d42cbc61d0b2d175e2ff85d686230cec1884c97867614a41884c95827205ea649c067049132460e1807f01950a2619f8288991f0df41ab49cb9396282405a8a66939702dc05c89ca9487290c17182ed0fb5290e36f82e50db117de30e85f68b5b18742d64a3f8bf216be2f085ae946728fc52183ff14650ede24580a1076d16462698590852f134c14b809304ed323604f80ca991715bc1a34c89890615d41f0849693af01fc03c89d7006a005a643c5cf0b8516a606785a8990b071c04545d980aa08ea067c64d0bb1032606781950191031e05080c6990703ac1fb45958b2a17ca1c5c05d071532062478111002e04d40d54c7f8cba175a63ec197034e031a63dc6210b7319542dc408b813e0332043c087001a022a63cc05d071931de097844098a312440558c5098eb01741c74c73813e0322638c483038231b424b8c6f8bd6189e314862698db07041a54c6b8a4a04cc17f417f81d60afa0bec17d032205fa634c40b01aa03d2633c20118cb074c631c04718c317142cac64f0b29317e10c81d298bb16242f84c5b8426093c0e94c59839209540eb458d8b1a190c27d4c578a0e045c16c4c558806035c07a4c5381ea16ae2e386370b55313e26d8288820f149c2244101820e003c0804c4b80ce0e32002c0050006313a624c0dd01b606aa058c0b11891173662585cc98a313741db4287867e0a1a4ebc15902c601e40d580db0106005c0ac816313ad313e27882b4989b12441db45ff8cba18e22fdc64d0bfd16262c485fa9897193431845cf8c9a173a30ac58d0c2918ce252835e8b17162c3194c498042007c57b4283867e0a0a623c64d0b993116070840f0209310e31285a38c7a168a088c111022a005a087c113021e005a620c5270276112261fc0930526030261ec03d03ed19462ee865d0ca1164631285910c7613a261dc0df057d30e60c9819b02f530de16682f483a707240e94c35986a1adc41483d70d611ade1e783d307761ada61ac3d1148b0f541df881e93af00e40d549c3805e0412011c0231386006c00f8a449387008c4eb80251385008e00e802300522712619c1c1068d) (ReplayFast.packedGroup 6 0x15bc0de808f00fa0c5419487e90266049414987c309b609ac29982870cae02ac2f0811f0ff9049655b8349177e100c2f585e1087d04760de829f00de196a084cb0d0bc9024603e86a91026024414f878d065e206419487e90a4215e40df831519c5024618a8cd4811f205c2a2807d036a071440b808f0d52024415082950f1a1f0c03f8c8c812301f40da8091016315fc6684091902e15dc18a80910c7e13a2048c817011e1aa403e84d10ffa028464884cc811f205c155881700fa04940fd83150cc2197c084832d065e1fa43c68577037a01bc66b84d70cb617ac2f185e50bd21f0c04681870122023c04a85a50bba174c31787fd0186098c13384e909ba02c411781d50a8e0a2c2e182ff03d6161c15787da82131b7c678807d036a06f418a881719ae179c2f585a5103217a4317856b09d213443fe85e50c5a151c299844f08be2014229880d0276122c26987c3067e02ac0e281ab0dbe04242d98125018601a403781770f1a03b407d814f023906d640b807d062a204c2ba83b1036a0cb4197878d03820a8466b8cc90bd2113c317845109d2203426784d109a6149c09d8ccb089506d640c8813102e11640e08575024a0c546648497052a18ac3e185ed07be322a091c1bf0082030624c8623024501f603e8c430182204c2bf81c70a7e1272060c51b0e1206d462180c10f1a049418a8809102e15e422d8cd9092e0a3431587c30bda027c6278cf918652026060878d05422022621c6a9197603043c686a9053e1c24060878d0d5201ac0438a6e8b43048c2d985a090133364384460783aa16d62e585f88b3b01040618c430931135e1518093046202fc14b8c7f0b39030603e84c90181047e29283830881030640b87f507a2030408f881300fa15fc3fa81c7102e1274238880506aa31dc5d343df85be290c0f5822285fb0d1c2da8122829f0b7c52181eb05060a2411f855d021e0b6a08fc8170762030440b807d06561fa4384845b0aee04b40d98125062a125c664861f0c560a542ee85ed0f8630cc04f82df148607ac1418289045e157417e82ad05ad030640b870900fa0cac3f4812d03660c5435482ab19be17ac2de811f01820f7c3fa40c18e120aac66f85eb0b4a179c2d981b30181047e2278cfc81831c245dd86df19e2030c060814f023d12063fa80410dbd01f603e8338889b14ac22643b187b61fd203eccb91026146c40c8cb910261c240da845d197a205c67b8335196e1f0c2b68125062a125c31585ed19160b7c3fa83b10ffa13640508ceb0326290c03e854f09d901f616d82d903de0ae4064807780fa01dc00b43b18e122064409845d036a15b424b861f0c0e135c04c83af07620e041c18359101a20242958145089a112c1f6848099ef32f440b8709103232e4409845d0ada06d409283150d520cd41eb806d092e33dc31587c30bda136c11e8c8b19f20a1267fc12d08ba06d431085b919fb01b40aa4cbd8e12206465c8cbd102533ee1f082ab199132f622e856d036a049418a83d5092e1884312862b0c5a18bc2f685330a8e148427487e9197a322c15587c30d5208f404f828319f307ac5214cb999720ce2660ca5514c6093c5374cb999821614384881919720c542b781b319e61aa40368cf7196a1f0a67bc2930126196a67ac02f0105196e1a4865b017d33ce13780c899e301043fa4cbd89a60a5465e4cef813e33b611e82869983205c19c881919721c2466086a900da0aac1378a6e9983071c66087fd014233ae13780ca998315ac18a84d1197a31de14a8c76997b337c32cc5b109d116fe29985bf0cb132e665c86a919770f4c3fa4cb9838e14d413783388a6b032c050851d8ffa0eec3fa44e7838e04ae05080cc824b14740958cbd10261d3c18a81250e120cbc3c6857903820a6466e41258a3a139c095857d024a32f4409874f062a06d422d85791992125c107862b0bda30ca28eccbd1026146e1e787f4825704ac65e8813038220642b6874f062a116424b8cc90c420a64316878d19721fa41adc5210a6504ae65d8cbd102620643a783150255055e04f8c9082570f5c22c83bd0d521ff405086e119223302094c56d036a117424b86210c5a18142dc861f0c0e01c467483a902aa055c1d385350a8e147428f851b030e04a4095840b09f219042fd84a30b0e0e1c1ad83b099d315b4671c45918cf319c24b4cbd99c613ac65e84e70e9e0a64673c4c90f1932f63a78ce7038a139c2c2849d02e632f467184ea99cf338c3a78339066a32e42754ce586aa2e9a275c4eb0e9d338e27385850fea0eec32e87fc99c304ec2254ccb99261ff43e180ab050d139e3a78817054e0c5467087f5096a139c31fc63f0bda332c66b4ce1902e15161e887f489d71b7c17b82e91715139e275854509cd337e0d98cd699bb331466dc5eb0c4e126266cc315036a116c6644cd78aee0d2232dc5a50bd5049618a865b024a1d3c197878d053233444098cd58fea07042bc83490bd6189c1e7849899a7027c1434cd188ea32fa667c34904ce33362ea85e8999706e436f4cc58af20d22092c709024a204c22d8709024a204c0da8315198a1fd41e78cc8995f027c6574cc98af20d24663cc6f092d33163a78cc10cb61d3c1538cc38992205a660c2990f1927be5d583a114e11b3602e80888b6317b431f4125824a16c4354874f054a1b7c01f89e28b63)) (q (ReplayFast.packedGroup 6 0x2c3c1088b9085cf087c10c8af285972824510821313c9042e24c810b0bb618aa060c2e70181042e173810b0a020b2a2c8c4b10ee5152e08b84268183042c06040e581d203940d5454588b2116c360454382f6325409b8248818315c40dd80c08a6b002c00880888a4b0cec09c81aa8a4311ac24e451d8a9a13b228dc4dd01560ee2275caf514d2095c5a5449782ca3122225c05b048d09de26983170462098c2e885d518fe17a413b818119ad10fe0e08cc487ef0ef41eb83cf0d550ede09c8c98876306f414b8577075331fc2f1834a8703152c2e941b18aea06fc0d8426789ba099a17fc3f70829099e055828882633144649808c825b04b429085bf02a9024609882fe811b02ac647407d80fa0244354844b102e023440981c701161f0c14684c70f19023628d808c824f0714133407d81221aa403e814f0142049a0a7c1c30199049e28e808c818f3124081407d80fa1c241d480c7024e204c0e3849d0afe2064191814e824f031c384808d00fa0e0440c845b07aa205c0938b9c8703031c384807d0bc1031e38480c70896205c09387090752031c22588170762204c21f806908d22034097844f036602341a481550fea150c2db83bb0c321ff431984d907020eda21fc1c70a6a02321d8c0c70896205c3848127089e1b82093c31f19cd031e22783a90e1206cc40c83230ade0ec42f585bd0896205c0638069069210fc093812f0fd22034246833b011a1fd41e783bb10261ff40e380a109b206ac1dc84818076108c1b440c787521fd404683cf0776204c3fe81c7018d112e2a2808c87530244354414f88ca2e72048ccbb011b023404881c3029e0ea403f878d051a022c3e1414f811a02440e1807d1736053c3c68321062e20643f48139192e032403a808b048d0f7e06f8102829f0234048807f01910246048814f07be1e3414682a10f86047c40b43df8122330c04680910e120f7c40981c70afe1274238880502021fd436f835501de2b2a1efc14f011a0a543e182a70e9e15dc1d487090366116c24b8c7b0c35053e048808d029e204c0e3857f093a11c44028ce50fe9053e27585790e12116c638812985be08b2048c709011a01f4330865f10320f7c048878d00e20c9454384cd051a1f0c04f84db050e016c0448019190a04a440940918e12206419187091032053c0484441833a03321d4c0c90119053e2b783df0366023414a87c30752053c6428812875306cc31585ed07520d1a1efc07d06462e6a1d4c2a7052a1d3c1ef87c2874f28f44f6820313f10d261a481550b7a17aa194c095017d047e26d857d09d90236046878d0d520a7c03e8b9b063e1c2418b87e902720c8440c8c97023e016c0428019005e2bec5088ba7156e2ef45df837d0432075420583018b6a0d5a0d8c4d1028302542d3411f8f1a0a7c0378a6e811b1aa40a0808d055602462638816811b01f45cd811f0102023440981c50162206418d87e903621f0c2c8809108d602ac40687fd071618820d8c0b1103215bc0e28069037a0c042cf8605074e205c2c2849d089e05bc2398ab7100a2efc20583a8811b047c03c808100d206f40468bbb08b2132c40c411f823e204c058807d173620642b7831b0fd214cc3e184c700fa205c26984e90c7231fc14b822f04e1047e537807d173606c43e185330fd20c6c40c84c9102e047c099c3a5174d047e5dd8c8908de187c40686190a4a04cc08f84410ffa0e0462841b1837a112c40b84c9037a15e403e8b9b10320c6c3f48459092e12043124141849a1aa40de870902820aac14988170f86136c2648819036201a41948813072316142764329829e117419441b18992206403e832300da2a1a0a0c70900fa2e6c191831910321fa40d887c3047a325c0ce814502820a1c40684dd07221ff4310c383176906c6354870900fa2e6c19188190c4201a40d88cc28c431c240368a6e83e307c415c80168c37027c03e8069087e1fa4677823d0ab20a0c18881ed00ef04f403b45e580f6320209ac135026e005a2f0c45d06462e722e9c63909d116e609a80f902f104762b783210239164609c863d012205e406f8ca68ad7038420781028a8f29c4535839914d914ce11e8270811b15e4227815f02d6125c63886250b4602fc180808d012a1f0c3fe833f092206ac0878a428903168c240861a8a3f12f428cc58b0b89024609c809088bf117c1d2839d1749117e5d5839b176d112e2ba8591093110fe096831902a90ec6191856f069106c6155857703620e9e04984d30b4d0ca63c686210b7206c403e832319fe05543f48127025e08f4406852b06210c060498293017d06d61368086829f11742b68496812308f467685590621023e0968521060101f603e808f0122070c0a7853502e60ca428d814f80fa02440e1808f036a053c194c81304cf161424e414f80fa02440e1814f0f1a099c40c832d0fd2022c3e1828d046209145a84267829e1e340e08579036a01f404881c3062a14b467484590666146428f8bbb092e04e4406828d0c42112c3e186050702323403483a6829f01f418a832f065220643f484590a42053c36f41b580fa02440c3c1730191053e2b781b918cd049612e8a62821307042bc849881231aa465d86a9011e01f418a80910b0a07140de849d19a2113c235817108e6206440688050ade147c092878d053e04241a441258a3e) (ReplayFast.packedGroup 6 0x102c4dd840b080203540ef802d069a073c0e582c903aa170c4d9885f0062161c02a866113350b260e781fd12590ac60e788b511760ac40fe889885630ffc458802d039e075416485c3093e12a42fd88a308360d8c1b483ab00260fc421e8443114a01541c34269839e080c2538269056222d445d82c9805a0d340e781cb09e20ffc0ea88b10b86128c261866111490ac620288ba84d3101c205823502e626ea11ac33b0c8908ce0d9834883bf077444b840b122105560aa81dd04de077a0f1c33b0b92171c2d6861301ea197c27d41df867e1eec3c3828d12050776134862082ab05540e7833f122a09d43dd4155805a073c15880d502aa080c2d581d50b8617242e380cf0b5a17dc30980f506ae06bc1bc89ab09e213ec27c82b7025b11942b4812c82ab0ac418a8155005a0d340f1824f1259055606a802d069a073c0e5833b067e13c40aa81d703aa09343c981dd03be076c3e38233046a163a0aac4f101aa170c2e485c7019e16b430982b5056e187407984fb09f20b1416482fb035e11942b481550a2219242dd42b1805a0d341588709049e2262384c793039e0cec19f87990ef60abc11bc23703c300b41a681cb03b60784384479386760cf419f881b0f8a08c43c942b1849a078e2f781e30b85013e19b82bd009e254c43c802d126622741aa85c3069a1ecc48381e30816256a0f1c1cf03960cec19e833f0fb21f8c3dd82b103c50d560e781d503fa2462027c337057a065c0cf835510fa21dc4328175005a21442f785c30b9216b4027461f839e072c19d833f1191013e06a86ff1182231418c834d039e072c19d833f0f6a07842c3804f0c3d23260f08587009e092a462c61d1121230619d88958f060c6437a4851849a095432b887086ab0cdc15e8355057a24d40e7833b067e1ecc48482f910121ed2403c24d04aa1884482459d839e07542f781fd049a0954310890288eb09d444c435586760d5423a889b0fc60be44284475805a0cec0cb819f067e1f8c3dd831706320c6c2f787870e0a201c2e4817900fe11d42d685f70d46200407b8357052606f41eb85790b390d561aa886b9136102c4a0435586aa214420587b3122121463d9889686ab0be419d83550fbd0cde19d833711960af4462886b0f66230417c81cf067e21443da4337857a2314466886b06760cdc44a88ab82da19161378330866f21ac45588d30c8a23bc27888c9066d234e2d688ef06761874464814706610cde19d84fb0a5a0cdc0b988e7073e236a464c26f10d522ae46488e107f222ac473817311de102c44a80e1138523261ff88ee9157101c44a802f11551bfe19d833d0faa0c6437f48ab82da31120f3c1e709420ad2428c2751185212662381e8908707f443a48358022021240fc00f002a020a40cc37b0b2908e60fe891a83c7078c11c84a2902f07540fe81ff122d204e1ff894a901b00b40e7820303aa17242fb835706f222aa404c27512351ece19d833f0f6520161bf84a5006612ec02383cd06bd1fd625287f48ffb011c2ff84ba8feb0dcc3f4c4e30975006e3f48021003621f23f4c84b004e20d23ebc4a509751b7e422824f1085187e19d833f0c3d18d628484f88b2b00841ab8595008d187e12582708c2f1a242dbc2930ee9073e0e785b68c130a4c38e45d18c12185a0e7c7d7039e23321c2c5d10e79073e475833d11de073c03e850f05ea23220e7c2bd118a23bc27881cf11d6155419e855f0a12145c17886df11a620ec019802106de12941a681fb0c3e230c31886350b12128c2cb835f008e0eac1c280b311ae31e443547d78dbe0cf419f87d71306257c4c2834d005a214410c81d50b9217dc31d83f907fe102c4be88a303f2038400581028faf1fa43eb87f5067a290c17a894e8feb1f5c01685550abe145c42d803306e216fc0fd81d5125617242cb8047017226923ebc33d0fea1ff428487d703f60bc23ebc02d0fae07523fec33d05e9012601980488feb0dbc252802d0aaa0cf42af851700fa1fd4019821903aa170c2e285890b160d7c25d83bf148625223fac85f0a1e2122280c029023614023f4c9711096129419e8219003e0ddc0ea85c50b1612f42848a4305ea251a3edc00b0026040a2dfc33d0b7d1f5e2e2858b0c3d1f0e18081d4857b0cec19e82bc8f67016c12547958b9607523c6c06704951dce00f81d48e9f142417a89308e13161c35bc5c303a9147e28f81d48b5703542d546298b8616243144009801217221fbc3f70d6e207c1e086ae8dbf0cf419f86c1807a07e2355c029023616aa354c01101050d76252835c8cc3110c63a465f828e14b419b44f78b8e184c27b462186760cfc310465b85c61e5232bc33b067e091231fc2930f8118e618c87ea8c67005408145db8bb60752316c16f1385188e380831b0e1516de11385b68c43016c121436186ee129401983608b5703cc2d581d48c3f0dbc25284bc8c37106c64d46198f6e0a543f9460581c2040a2f0c7d705c61b6a2edc4f90ba7184c2e345bf8b7e0bca2dbc5d3067a0cfc39e85b70f65174e19e82f111f2174617082e30d8916fe2aa833d0abe0bc428b45b7852223d22dac31b0fbd169e2da81d28b3f16140c44501842a012463081d48137026c04e801686570cac64b438388a20e0c1de8c2a865306fc1e58328811f0c94118808e85cf085457f412d863a04b2165c2cb05ce))) (q (q (ReplayFast.packedGroup 6 0x48e0b781228dbf038c15f46c78f1e0c6c3c1458780420df401881e90b0e011a35bc1c302e91aae04f81c301891a7e031824689e709f412240d989e6036228ec5590a3911ee016847a83630f340d84277852a09da32fc02903a90ec615583b08c9306fc67d4645803e317a096c02d0259186e207861a8a43071429046438af230ca31dc26d089518d605086c68c431234620461f84b6093c5b2460786660ce409c8312864f100c193421d8596083c10e89f088db110c1c7444988da11222efc46b024d176e02d8057050d11261f6813b0891066e0cd819302ed176601b81aa8b770f3c1e983d10d710b9e10d822105cd16ae0e1809d03550dd62ec85ab0b760ddc1ba45ab8bb216ac5178373146917662ed85bb0bb20dd22edc5ab145917662dd837f18350dd61ba8c208b770dec2dd45d381aa0d522ddc37d06e230a21bac37f06ea30722d5c5ab147a0dbc51c45ab86f20db451d459d839e08040fe88448b27124405081aa8b1f0c64383452f80ce11bc1c7450183f2089a249c57918e1123e02d8248864f00a419343558052314c0ea41d78392075c64385d8865708f419541b7836e0d521afc53f06710d562478491092506de17d835f0b260d54277858f003e0864245848f07f207542e38613036d0d7e1aa848f091a320c1af850107f23272280c58f04321dcc2e3861309e2122c24781b6895f086435580070a0112b61668c3a8957084c1b5c52f0a3207521afc48f09220daa11cc23906bd12a610c81d48473129425382390952102c1aa44a9894a129c1aa8239005612a423dc4a1095508e625284a7094211ec2548239005a164c1aa83ff095712ac6568357095a181a255c4a1095612bc2ed45998ba607521b5c93706d623da2c9c48f092223f41b5897e8b1f123c248885306d621022c3cc470b2515a601687c28953123c24884a88a97084c10c88468a8f16642fe447b882e21a4457847b114114be10987e888f7123463a8393115106a60b7848b091a104c23d419983520664066451182e2040227ec509193d041600a810489f300c432144178562105a25ec0df01f9117e012825d0426074a20bc41708be104c17d41e9894e00c410681e88953129c2528493917e0dac46a435386a60ffc31d4479838215e44eb834a88eb0dbc1ab445f91520e6c4504417869a0e941ce896486bf123c24884a7094a23ec1b5896086ab123c248890106d626221a6c993073625ba1a4c0df05810c9e27782b718a90c764ba82b113320e4c4d442fb8916123c21942b5828e0bea0dbc1b709f108e620782b48343122c0cc81a1091a11ec11c817485f714b423e42c98c921442163c48f091a320a162c48b091e10e215bcca909f505062fc85990282012215ac48f091a03841f841b78a1210e20a0c5f30b1617e42cc85f10b121294402819f006612ec02384d1054606dc0a042b1891a12441c442398916123429f8478846b14ac0a2831083c7117c2a341e1807a0da20efc43b03ba16042b241dd8876140c21941db865a0b020cfc4a506ee00cc1af418f894a0ddc25e4155882e10ca0a8c2cd057d052e283854a829300b42f7412d804a007c4e740d981b20adc11a85ee824700bc08280f3802a0222069c1fd03a5025e2218ca0809f0cdc15e804f02aa04b401683f90676065c0cf833d03c6025c4998807128216742e485c70b5a17dc30985df06ae034c37f87d502f211dc18d87dc81a724cc44d83f901a603cc49d8c5509de0772079c9331136052c499889b07f203dc19e831b0291034e499889b07f20cec0cb819f0f0603cc069815101ee1c0419382e302f211cc03f852f0fce1a7c1e7812282a3226c06b893b029705440ed40f3867a03d4079832302930b8c3a784fc812f00b41fc81cf06760cfc0ef88bb12b620cc06a859d0b9216b42fb80f506ae051c0a8814b02921bfc4dd82c706321ed419181e10fd6025c238818f0fce18ac1e7849283bf073c19d833f03be22743d9889705f211d43da41df89e200b40e7833d01aa077c1aa85c30b8e033c30982b509f20b1428482f51289077e06a84f1005a077c2ce41e3805a21dc432887910a2224406a85ef09e2077e2e185c90b8e033c2d68613056e18740eec31d09f5072e0168817039d04b619b8155009e0fe415e81dd10ee219444884f101aa00b40e781cb049a17bc43a85c30b92171c0fe80cf0b5a184c2d582b70c3a13ec27c81af0259072e0e788430395077619b8155009e0fe415e823903be077449e839f1271077613781dd005a073c19f81e3122224b412782750ee9078e06a826f03ba073c27881cb03c6080436f85ee8473203445c41db881a24f20aac04f07f20cdc15e893510fa227c0aa80d5039e09bc4bb84f10472072a0aac935039e227c0aa82c5128e00a44a9859d126a0fe419e85c70c2625dc17a84f10c6905560e7823901aa00a411b8976809f013c0aa81db113d09a600a8084846f13c40ea82b5046b033c2e141e78d6e311c06781e683b7076c43e8977081225b40efc1730469076e43e81db067e1eea0edc1dd121220240e741cb8052078c0ea4155809e0cdc15e815510ca072c15e887703be21c406a802d069a073c19e833f0fb21eec0ed81d50c3e170a0efc0d50396073c19d833d067e1f643f182370f75072e205889082ab0554435815503be09a40e584071171072e0aa81df0562) (ReplayFast.packedGroup 6 0x52c21c489d913a28445de837d174d227644e837906fe283244eca1506f62eb244dc61f032203342c9803690571cc414a875e874f20ac1d3487797ca287c1be8bee905720ac106821915bd20ae5978201168920364068a2b14460de4513480d901a0dfc1be8bf6901b2fec1bd8c0c8f2f00c41b9470f84fa091a1b9c01f18c607521b6c70f06e62eb41b68bb28e1f2e9c5d8836f17791b46368831f06321e5a368c6f7062e1c3a32dc65b0da21b523e9c577069508de06a82368fa315dc27446558caa2ae21b9c37306f22e8a3e7ccdb18d91f361b88a948f9707042bc8cdc89cb15dc27247c585261eda3dec39b17d91cee155873a8f7329fc0598a1e8f0311c42a0477d845a0b3c113473b85261f4a2b8c1bf0ae119463288cb103f103ae07583f488e711cc09346bd8d7a1a5231fc2ab0c7d1af614a86a68d3b1a7414a86bc8df70aac37d46b98e761ac234cc69905561df234cc6990d711df614987ce8e770a5434b471785261efa34cc2950d311aa600586a88df70a4c3e446d782f6104c0ba468d852a1f42328c03903f1187e0c986d68b1f163c3f345e78ae615dc41545bd8e2e0a5437d429d80b2015c0d5429b853a0a6a01bc03706cd118602c868c8883018c0d5435b82b202220c8c19108810d6630f8b1704a22bb2192c1930f89048622c87b2811f1174192808f0ca20d6a077c31f01de118409041af87ba0d62090c1af02420d1a2d9c0ef03720c8c2318c8b0243179c2f585b30b7a048239cc78f0efe1bd234fc30d0d3e0c3a36bc1a30199054e01780fc8243054c090465b85da196a346c15f011118ae5968371164d087625884b70e51086e10e821b05950f0e14683c28bdb1de4149868a8b6f1df434843c582760fd21e1c29f0d2d0d6634683c30d15061e1e284c5030d06ee02f8246830f061c1ac83c509b606ec26c828d101a1f321acc1870f1d06ee0dd828d05321cea0ddc78105221cb20c3c877051a0f142db887709b615442ae8739030e145c17785ec830f0f1426c85b7037621dc2cf852d09b60d640c386d70642303a0c3c18706710d661e2852d09b2136c315842908e60d8c19c86d70f6e1ee43de832106b22ffa315c62b00f91ce626d82990e5d1b5e3db83bb0f7118ae27a87ba837721dc14683c50376136c36b41bb90ee0f1426d85510aba1ce428b82df03761f2a2f6c0c90a02226c24ac00b0022070c04441bb837615b422c84950c5617b419083468e7321dc1e284db0e721f2e14687be8e6b0a3414c87348e7321dc1e28739051a136426d889d101a1f2a39cc3c509b61ce444ec1bb0ada116424a862b0bda0c841768c8a9137033404e85008fbb0bb43ee473985320a3439c489985320a3439843ed88720fb421d4897842607f44fd4877878a21dc26c880d0f09224617686ce90ef0f1426d88768e4b1c941dd872290ef1dd4148871e87db0fb40a5481b843e08141088ae0901b0dd440282268b6f0f1426d85b70d120a3434a45b7853e0f1426d85b6901311bc670477d85261df23f4c68d077a1a422b8c57109311a1e03686f68c1318243f4829905221a1a3f4c6090ce20a343394609854a0a7c3044547822e0b72023c03306c2151c02347c38f8629441278a5e8f8709741298ae48f53274c54e837d15210a763f4829d10111dfe22e83230f65173605884cc878b1dfc3b987c30b9a1dfc1e282990e990f162e683c50efe1ca426e87a90f5e1e841e187eb9036087c10989ec8b9b0a843bf83c509ba20343b987eb0e0e03241ba85cd0112002c1b3481b965e084451e480d8efe21443bf82a106ea1faa321c579198e190a085c57102151dfe1e282270efe07b426e836706ea1fca085c1bb02151dfe150877e8f07089c0f582f504591dfe3c283c5044e07b426e836706e90f160c283c50e3b20343c18876830b061440d871d05221dfa3e0c37d06ee2c821e2c3c50de70a843e044df93da2c8c1be8b2e878b137c11687c301921e2c22582df014215641e280cd0322070c14a86f290bf00cc2ff87d68f270a543ba43db90be089a1e2c793078a0f6c3d384dd0f330a543be47938f3e0f243cd84dd0f251bce3be86f303821e6418a831906221dda43cc01f0c8a0ddc0198c6290ef1a4c149877e90eb02e43584871822e0b6a288c4130a2121ae01681d4909321242e1486987fe2dca432c01f005a280242fc1eb05e9061640d871d0e51054e0c2815290131c8c15186788ee720243b98729054a1a4a429c367014e0a0a428c819007a13741b3467b8d0219ec423c3c90cfd2036150880c85fb06e417e48178542205a404c2a110112106150884090370a8440d484385420a643af4841851a1f22419c1450625206e14c828d0e6d206601e81f4900f277c10389f08fb300e440345cd81461f620f4c4a703d2173425d429b8ebe0a6c3584817853e1ac23e0c28d0f81203614f828d0d35202614f82990d01201e16781f6900b00f41b347eb854e1c8a3f4c72305521a2a368c2e50da11f0e0e38c850f851f8e05c881885930b242f347dd83721e623ecc05b05051c7614a82a70e391f560e087988f8f0aac34447c5834603123e1c0cd0142137a3d9cca518de190a3ccc57919b6190a2ffc5ff008d1e4e14a87788f070a5415586868ef705cc043477385560a9c338474f813e0a0a384c7290e5612c43914707813e053a37fc05b0109)) (q (ReplayFast.packedGroup 6 0x6c02888cc88f7246c4a9846b121211ec12788cc88f7246c4a9846b089a0cfc3ba446b84d6195a226c1cf04ea24221c5c1b9037a19a21a6c96f09220d34246844d0716264a226c39313450d3644582b1069910062cc88b0870f13bc1f541cd839a2b041ff8abe839b102c2008bd480a301440e983870b86127c2e781cc882308643228519031d0e1e42481d2831b20640bbc0ab1009050e0bb8c6f0d6d04ee09d81c508d605e209fc143027d05160a2852b061d062e35783d91051060e1fc843a827f04fc00b4123828a1132082c4d9189902ee13780ba81ff0ff429888b080cb01941c74083801a041202ac489090a015426183868007000c4b98003119e020c48e40bb805e048a041c4f90912120c271884d01720f8c30885cb0951000e0418487000613e41d0839f072623a44c88889005a31e42fa89af0176186c45b840b08f612ac49440bb805a260428d835d0c7617f448685cb18b624a2001c3a10006020c27c80bb0bea008441e40bb800621b4471866107262362001c487010613e41d08003049a0e4c01685f50912120c0a483010b8617241fc840b0b12183c1ae885d10c205bc05d80af07c6138c3ca40bb805e207c07f4003872600b42fa8411099a13843058867010e051c0b78861005a12240c1818b031a120c205835708f617e42f984ab0b5e172c306800301b212a41f185a10175219e01685f5110e220c2368443002a10341fa460b89c200b42fa8489090602bc1f1860b0c2218342c485cb0be60d741ab840b10ba00b42fa81d504261e56439892088230e4c0168489090614fc43380af0822138c10983e30f2a1842208c02d0bea2484208802d0bea21ce330892490cf00b42fa88671106263c043826908de11dc1fa4867805a17d44408411910e21ec22184110ef6219c439825511f522063308c750c42021a430c8a70cc222ca42ec88710ce186c44040038816000a243c08309f2121a208c4111941025e20880968beb0ffc42e44878bea10141ff83a10726121a2fac3a1073e0e4c2fa848710bb0d5c63483e6890f223c4dc89970cc226c21f3c485090e13bc1f345f5805a23b227cc4f906f60de442e44f992e60dfc42643e982de32aa041c97901060dec4304083810622f4242848712f200ac1d0839f0726224c4de899d0cc226d406b840107d218542fa835680af015c02e8c4c86bb1224243835c81b3085c32f408392f223c4430890301b2261c01983a1073e0e4c44989bd133a24bc017816f00ba0844041412382da1b3206cc8f110c2048c47f803d005a0e841cf8393112626f44ce802f02de017463a86cd002e110c126826f04da037c4da895d122603644a14123925e240c100803101721f8c27c83f9049a09741cf8893024626f2481c37f1381020e00f8089010609340578c648c87070432147d3867a14142b247c189b603c23bdc067071d1cde0c384ec84d3003c13446fb96d62dbc1bb8a008cd71bec34480710cd51bee036806f0de91a1e03786868c571bec3e0862a8df727c44f4836f13d51af6137877a81470e3462580a3050d09e629483128133026413c46b785561f4a24cc4d9072105de2ba81bf07c21262026c1c30d6e14fc0bb404b8142053a000c04d0002012a340c61d09e20ada339c6730e6e0a4c34044f589ea1fda07bc4d101ed0d2e1a5875a8d731bec35c463f8c7e1af2339c2ab052a19ca3b7c1e1051213741b146838d060aac3b747c78f8e1e2a40bc8170d160aac3d04807900e30923e7c7850ed70c843fb4769880e2eac5e3840b15750d2e3b584b10ed10b26164834a8cb315cc1a2c1c10f9d03de2bb8659068903c62c084ec800703dc00180f09203072410080310012074a47ec75506321bb247dc40b06012326539825716a923060b788c08953007c25448098a4e2022438c50710e10ede19683b682830ddc0a048bb873e0e545d2482b8ebe0f543ae47c990560a9c14887c8916b0f443b6482d87a20f3c1dd882c900f30c42008ad68cab19544648aa88cab0ffc2058aa6874722ec32a8bc282670e8c0994407880e2af42028ab4880f10242038bae89cb13943e947d1900e22d2395c7d10fa51c861bb803306e516c636182ed0e55030639087270d86030439543c98eb21d741e4875e89cb16c427248f98e460c7c37648f78fa2335a47acb9117120df450448ef8faa1c9a473c9d106de2752417c4b7096a20ba3e8c5b10fa1036617c80d891c32c441cd8b1487f710141fd8a4091af295c1008a5a912f271c10189d49037295c1068a4a8b0f09d42c348079036225c4034301829200b418048d595862b1c1ff8ac4841708544f94209841223544f889df0416279246ac8d5042e07fc4fd48d591aa2882104c8d70442082410a8ae091af235c56d820d161d235e10c82011681235610189f491a700846564587841a161a201c403081610045f8440397d6100c5f348cb919627644ed83ff13b9232e465840b08022902465ca37080628c2464c4011665231627884fa918300bc2088cb2916b230450a88b513c523064608c3f15b1230610c8201167122fe50a821713c522ee5e1840308162ea2079c00f01e522d610c820313e522c627784fa915f22bc51589e7040627da457c8af163a083456e48af840208645a148a9964a2a8c2018b288e670a3439948a58eb20ef43ae48a396aa2e7c12a8afe9143) (ReplayFast.packedGroup 6 0x1236246851f162e2264588837b13cd147e246824f06b2226427ecb5f06f627fa14ec29d010912361a0848c892f09342664491849a1822246c48d04b6094412f8ae50c762942246cb07049e09745ad863b14f1122e3c9878a835f06bc3f444758222109a1e5cafb14de09845cd43c781c604620d7c1af07961e6a0d7c1af078e1e9a1e5c3cb0f3d04966608069024a2bec12b8b50882f1a5c1488678872b20b452287f2856b0ad429a435194d62e9c1cb8ba4807300e401a81a0869b102c23a431d86fa08642b442fb8816187451f835685cb018c0d0403b8e7a0b9403e4009801200ea173c0090d05031e00480c684030024100429d80120a72163c0090ca10b1600487d2856b00242d541df8012077a140c009092d08e6004852481cb0024072421b80120a020dbc0090c9906ae0048c48835300242b241a1801206aa0ccc2df05ce086c45f40ed801200ec1b3405387c21d92004c00911a20664004886f107e0b14284831d082e23cc1be82c70816234a004c1a900120b1400f8509063a08e410c837d0a3d00260cc8009082e21fa004c1a9003e07240cc8395069a1234248838910fe25941a8805301da10344b580d7063a06dc00440ed833203b40d042b18f661e220d4c84f033220dc1cd82b110a906661ca834d091612340cc883f109e00b40d4883909fa0bec206886310b2035c2a585c90b8e16b430982b501e9152e0cc884f107e21ac2a5831c89fb102c431419983320c7411c896911be00b41be82190ad2147c1fc84fc83530e540d4834c833315842a9848b092206642768c3490cf17142c587d6856b0ad44584847803e147a0d0c39503420d32163c4ef09e2239416388c68de312c425a86f0872b0ac41ca8846836f00c401981b6908f25941cf898c872b0e641ca8968906b002c41a480b88d2062207bc3bf01ed1256325849503e9176622c864288a71164229880a807700ec2ec47f580ce091a268c4d1054223da2ffc899053e027c33c4081810201e408843cd879a211a1adc213003e0ae601980b90bfe1fd202cc05906b5094e2ae85510a2d0496129824f0249094e576825314a907fe0fe81fe81a700b4069413d827a0ae22cec02d03a502fe2ce80be90c3136c243438b83820e2a001c00311592176001892290af000c4b3484d8006215a425c003134d212600189a0907b000c485483b8006237240dc00311091f0e001898a8f7b000c4cf47b5800626b22b6c00312f50a6e126829a811f15b4047404786ee011a390c2190e41175e52e8255149d0a5e2698575052e175c1514009801212a23cac00312a91dd627c84368d4f1a9c44b89c4846706f4119465987ba19623b6ca5304a62b9a3b3c24f04ba2982374c3d50c85149e293854085730ae418946c388360782339c44b061518f60b7805d19e9189631288bb176e0e4c5d54625976a2eec1cc8ba68b9f136407845a38b9e19ca0dfc1bf14460ddc5fd41bf86e20dbc5154143837e050a0aac3f902a90d16676819d0c7904762bc8344812b025408e420b83fe082a2b8c5590a81155e1be8b7085b7141416d44e987420ffc54d445597f20ffc60841818aae1502097c12f08aa0c7c0c0409387ae06fc2b8806f0c4a168c0494329853e0ca2151c3e1054613a235dc7c316922bcc12b8a668467134411946238736301a16bc50505ad17462e8862280a3009402846b785a207da353c81b0432235a345cb4714ca095c57843b589b20ed2306c5b10c1918e6152868a8c4718e4311469b85d601f2343c5bb10551a0e29d85370ac916be2d78b088b8317045f4429385261cc2334c4f905e1198e3a682950e5d184633a82930e5d17d630885f50d4d184615382ab0ce9183639386e90efe1cb2305c267071917f63b383cb0ed9169e01685a68bf320441eb86a68b4f169c1ab45f5854a1d322f9c683054e0a9435d45d18646188a2e7c2a705220a9434d45c197de0e8454045af94a20e84585408380f2020a2d0c249048a017c144459b82fe2dfa2ccc09f051113fe0508104883309b424743af89fe04341e684d1012a0ebc2e884188a8f151c2cc8671008a198a2ccc04300821b0a2a3c7230d1600fc36944f98a0e151a261c6870d151116222838e87d717041f5449f8b12067a243c1eb05110b8e17182950e5511ee15586a28883086443c428f867622aa119c2ab079a23da0c0c0710465030e0e18178817b02f40c080c2817f073c41d82051185024e1478093017d0806121805f088107fe0ff82011411082e1058b348807100c46a444d81d6052a157c2f705b5079e2878a9683cb2e5453483a1173505d60ba8a7b14fe0e4c53e417582ea2f941cb8be282eb0e843de414d8a0a0b62039c13502e9006e48d833f003601cc32b8909089a09443ba40738036246c19d833f03ca1134136824b10fa233401281cf03fa09340e985c90b360534039814701fb005400680fc80e72334012833f067611343c6896300a601cc059884a829b0cfc19d844d0f1a258c029824d113e0534149807283cb2334126801b06760cfc23d89090f1a09b44b1824b10fa0d44029887d004a005448d81cf03fa121c49a82af03a6079c2e18007188e0792243c33b067a0aea157c87d06760cfc3da81cf004a0abc480884a88f70cec19f82bd126a0be43da401b9236073c4a9846b121211344258031040a11ec126826f10fa)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc01d83bd05410c1600582d302ba01ec00c863b00ea070c1278227045a07640e78039002e07640e780190016093428e82c7048204f419942d38016093c1268265898a0ce212ec24d0a6a00640058227045a0ce412081f8849f006437942438032089c360862b04ba0c12120c00b049a09020b5c0190c56093c31d816a848314e429e81d9039e0b440c381a8803309041218265195e006412082d30ca50d1e1428287061f00d40fb4305860a239c1be87cc853f15ec16242418482047c132c24304c90a66079815284cb0a641ac42418532090c126800b04ca0ce41998241099a0c3c121829e861f0cfc04f81c31846068401c81f7021e01ec192429f853e19d2182ca8f15260ddc4e7424384860c1432981eb045a0c1e3e082f4860b09340058227045a07ac12182f509b60cfc2628333060e07c2072c0e507e5090e11381ed045a090c3c1833f00160c1418742d3811a2014169430f849a133429c81f0860b09f426e836705a718ac127816a8573168414242b7802a0462150cb0b049e2d7214dc3d50d490996182825f80c60922128c3050341090e15087f2847314e429e81a883e3144c28a81a8834f065c0d380cc83bf03340d3889a837f21c421c40f5856e03d20c1c02110bd05ae37d816b0aae280a0b5c36f06e228120a0c07100de19b2090c1bf02422fca06bcc4d100a0dd2065cbdb17ba0e4c5ef408f80b619cc12140898a0a145a00cc2990919002e00580cb011e089c08380190306313a00cc00b011e09340f8829a801f06740ca817880170944065808f049a003c26d85db020e002c4f38b11162e2c74010821f05722c4c4028c5118ea0e7c044843d163600bc3308b1f15422c64205835701ae31a41c3400b81960944083800f011e136c27685850a9a159c2ed811f00d2093405c8707053202240058019005e05ac28d83f7164627b45978b2b154a05041a68b3082d7136c19f8369100a31440ef8c74820f137c08389e906fe2c9a083c37906f627c205cc321063e1c52007c25100d2032c047824d030e003c4f38b17163a203405c821f09c61ac43af809f19a63214066822d045e20a40d682df04ca15e46668346801f0944065824d099a003c04380b1102e16ec26f400f84a2093404781870bb6022403d800f06ea097a007c191049a13341288187011e334c2478c990bb60224007833f100a314463a86c305a6041a0afc16b02be0682044c0850e0e0222003c00701e907c604f835a8223027c19f807b02720edc11c81f1007204441e342d385ce0b4c15f42af86ee217a12fc2a104bd09460648250851b047c3b5425f863e1c4212dc0b90d410946065825104be295c52a85650196094412f8a5714aa138c04789c501721ac408f83210d6909460658a5316220e8458b4183853217fa090cc0306fa2892065c0cb09221064047825109b60934276854f0a9a16040908c23189e06740d1830f044e09a415782be8243094404780cb0922096c126828d101a04845158bfb181a306400f818318ea10f41cf8c150cc2304c1ff84ef06ae1f8c2f8800707d5060e6068bfb07263012090c11f09b613b413d880d00b60a342c2858109c211245fb8a2317fa007c05c82b917e620141d58121019a070c044802f1592060c1b941218d661abc35a850f02410dce257865f06e612ac2e485c7000e1284307861306aa0f8c3bf84fa8893136c276880d051a16142c0851e83bf11240ef449184b60974545821304a2138454189cd06fa2a3425485690b8a102c1ff858b14922a243eb861b1509123614f867884a3023c1268251013e0d6c24680cb0832023c128809f04b609342488497032203341168c99038613f6079815089232034421448d811e094404f824d06b6096c12e8a8b04a202bc4e68a83151a1c8418e8a8507fe078420d8a8886b7061c144435985421d32146c213042228aa128c25b04a2089c406829a84a3093412880cb0832023c3b981eb099a021c13482bf076d094612e825b1506096c12e8a8b049a205c1bc8a868197093c12d808f011a1d9c5af8c7916c60e4c5b2408f86b6032c31d85ab00d20cdc2b0808f04a22bbc4f0837d00422264113835b04a2278410f848d049a0d640c882b915d61b0444d82cd038619cc368408f86b6032c31d85ab0c3a21041ad89e7019618ec2d58b1d0ac202bc573858715ba008430e8069066e123412683590322152c40286c11136136427f82cd0386071c2768b030ce61b342be802f15422c7c17d87df0fe21fdc04787b6819715841ad84fd06b60934328849104be091c02f80cb14aa070c2b2831f051a1be2248c24d06b61244328468388460d92328c76d04a2097c526464d85321cca2b0c5610785187658e837d13cd15861ad85610c760d642d58379163a094457745ab96220944574456186b613f42b0825f14aa15961bf89c48ac32c5c1bf89e689fb2c7412f8a5686b7158431d84fd0ac2093c12d848d049a241c1ac8b6704262d7c01683791132089c1ad86c111360b0c16681c316b203cc0a98aad046e2da227ec561049e096c1e1863b09fa0d622b0c25b04ba2a2c54380c904b609741e1837f13990d6e127825b06b22d9c4ff835b16c1154e16686c0806300c425387fc8923294c3fa88e0891b123431d80c9045a1242246c22d0919152e31a839318f22c52292c5810e6d147e21d83f90ad1) (ReplayFast.packedGroup 6 0x17142c584bb094e2cf459f83a114b10e1603081a086430f5c08e401786421d42004c0f902b2002400b42d785ae0b02149c417052619e2160c2c1070912d625a87b080e301c4037866e8b0f19e43ac82330ebd01ae33c806b0dd915d60b780868acb20142b2430193c60c04506456793961ee45c5456590e20d8a145c4dd0515158633c83d70eb9155e0188086851702ac14542e197de287c10c8b0a85830ba417086d881c7038c160429b87b20a6a2a9c7e7063620522a6c76306361d522a5c5b50fed14ae32a88a88a3f2fd45fb8397150514661e788b481cf0f3c40840e381c6039a17dcab3172a2e8417d8b7a8a2f1c8c3d184b30f41141e00582130b4d13fe08e87f089f71b3c174871e89df15ec28b4185830e334c0c244eb88f220021f8c44307e113a63a683bf0e8510c6218874089bf2e9c57d8bbf11f62ada268c7d9043512de4628b7885db1a6c17686c4873b12dc3fa424b94de2ed41ce8bba828b092c0a2877a896f146c62540638272018a257cab708122efa1e6c6f10e3212dc37740538cf617f433d83cd00a512ae17d8af0894308644234495877e1342151c1b90545014612b805085970b2c44a42fb80560bea097c00b025d12462058680891f15fc40540d38016034a171c39309d10a8e26982e2841b15d415141e9841a07a221eca9f1556095c5234351854a047212ec25d06a22ed41cd8a6e815b02b40d0435986b216c220bc2a5082d10c617486da875b2e5c1d68b9a8797043c16c43bd802207d2073c0e703410ea637683230ec509462c085168063131c0184099813228a2031c0630495083e38183230fed026660a8b1b08223002018c43d00620264448807c81330264116820f006202641e5857d09da061c26c87251715083e1288c23079600c421e820f0cb607ac2d8420f806209446428707041d0946128809904590bb6176807c84a31244105c4950191026624881d9039e0b7c018848f0192064430f820b0afa047c27682b5030e13640fc889d05de1b4c3bc879b0f4606e404c85730751082e018820b0b0a10c2105c48f04161f04128420b8922123c064851d03220b7c018863b041630dc189820f038604ac1de420b892206440ec81cf05be00c407882ef058e061c0e1889d04150ef6367878900fa1b1c3ee83bd0f65125e40487ac87e70fcc3c74491844e123e1e580310e3d083e39c878884171bdc3d2877f0f3d081625d85190b3907fe0ff8af313ca081456d41ff841607fc108820f13e9123601c81f4889301d403d8016879710f40fd83ca888f10e421d840f029500ee08a803a887b00c42c0843189da061c44e878487e70c8c37a43bd877a11643d543eb8f4a0c8c37b43e387c60fac58e821514550fae10b822113cd0f8e5f08b070432286a1e3c50708610d6617582e90da90d3608e8788868713e440c814a834f0ba417586e6806313140184183969a0df44fe4031819200c431d83591846069c00584e1015e2bd45058b9f068608643e0834c8063069c0c1800b09c202bc65788a300620d66005889d0ed500c61ac8af514160d0c00f881900622cda1d6c3ad173104fe09f844687070c84385436986421d8a18bc7e50fce0e0c3f042cb862e0c7c38041a781920f1c2c08cb5049a0c540c181a70322187c27684950fa2098c15a84d906ce167c0c1800b0c6a0dd445283688333066416543c7878e071c64281830016227432587d10e810f1e1e381830797066417b82ca878f060c18a800b098a22743b1875d08b21b821e1ca751602095c5ab43ab94ce2e2c1d08b88870f29bc5d383a517750dce0058a6b15ee095c5a6437190ee0dc41bf837b17d10dc650e8379144100c6106803086d31f2c3ae435f823a1d721adc0090d0606821accb9f14160df45ca434395ea2e7c505821906850a3657a8b9f0432282a0d6c01b108a0df44954183849a03240c1822d044e0bbc0ec81cf0322187c3e082b503f1060e1ac822703b2073c06481ad015e13840fd800b049a064428e889d051a0c4436881830386226a0c1c00b03050a36146863a8307228c0c1825500160db44518865169e217c4fe4359844e06b405784e103f6002c57a8343069b002c5058b9f100a2e54095837d038e147a0c1c9e315f2060c57b434395ea2e7c5058b97003e0aba182c00b15e609545a442f380162bec12a8b5084c3002c1e5425980160bcc182826104b22b8a182c00b0bad0bce00584ea85a7002c5c38a6704c22bca15bc503023106b606481ad195e093411682270322187c28e84c503b2073c15a81f9059a181a150c70308b61fc2131c17306bd09761a883a1072629b20d6c315001608bc06480690c76098c2ea85e9045a0b7c04f8315001603340d6834284a3027c43082f4849f1df417a4059805e0162121c43910e2290a120c251040105ae28b850503f100ee03a85e4803314ac419400b80760064126800b0c1104f600882b68017093c262800b049a0ce41998139003200ec1e18227045a04f41278243059a061c28e83130fea06ec06b413d8032002c113822d03b2073c09e824104ba05a40ae82c6827b089c11680190c7600ec127800b049a0ce4199815d078605ac2a9851d062500ee064824f05a6070c095800b02e609340ae81a70c3e0ad406683050b3e01ec00c863b0c9a1cd404d81f50fa2131428e800b049a1cdc1998581027a)) (q (ReplayFast.packedGroup 6 0x1eba0dbc1d9039e06da0f0cb7505f22f420efc3d31465075e1938bb8837312bc5dd401d803a08da0cec3ad0b61062e3ba82f482a7103c45040a18142147c1ff82e31811051641184b31049037612e859d08d20e3a033c0dd113a019a096c12d14d503de2bf818881bb03dc064826d00ce0dd404c80dd06be20643e8866281bb019c07b80c904da0dd4137880d00fe132c0ef81c7087610e420d8145082a03742e8414588fa08d42e84143852a1eea09dc0990d8103de03380f704d604ea07bc067113a03dc31f41338e761a7204cc08d013103de07b806706ea04cc053842d07b504ce27b80a78ede029c055836481ef019c44e863f00ce22742fa806701ee08f411f8133067e20341ba889d044e132c13d827d03c21b0c2a980d703e210ac2dd844502a6115c1b841338266132c03380f704da03dc11e880d113a16ec3f587a907b617cc10280b3147a12c4218831b0ead04ce0998066827703dc099c63f113903de046837501332014429400982c60022041c2c7044d019e033826f01920b7c04c806704d6023418a823280cf020c2658067049a0b7c07b826d044e1f4409981c700fe1d3c3e481430ebe0ea41df81df0b6104ce041822702661f4416f818a8267020c07b87d1044e09b42658283050a06742ac83110a9a0a2a07bc0c901ee020c16f81330fa2062a099c0f7010609c411f83e081ef020c11340a187f62ff2041c0830996019c16f8133038e032403f820f019a02843f687f30f6e0a5407b413381060b7c04cc6b9074e118a041c4cb00ce093404181330a12160c04c413382660bda041c1330996019c126849b190a0bdc217842d03c2051428d81b904e2020c2d34099885e10b40f08cbf041e02641fe87ee8267019c0f582f50b06142413984cb049a10bc21681e1190a146c0dc8271010631e40eb813b07de04ca0ebc20f046506e611e854b0465062e3af814307b219e20a2c4d3054a0a9c35841438f921b243af81b90e6104ce2d387ef0a560c7446584110266138c43a41338482309c0eb8ad080cf050c13680c9028609b4135822f049a0b7c1fc8133028a019c3e841458ebe19e41d8873082670fe40a1826d04d6093411380678d720b7c12e813300ce05141668c3b0316137a1fcc143047a0fac1fc84cb08f6115421581e10a96146c2c3445585be12f21fcc143047a09ac12681fb0996152c16f84bd07f20e9c22a44bd8a961fc425e84570f6512f641388230d5a1164324447b8fa2099c2a6858687d70f6c17b43e18fa2182c269825c86bf089c17786c082a711ec401414387c2093416f815300fe0d7c0a185af0979050e13781d9039e132c03f82df036e05bc0ac80e101be03e418581430a960fac22b87f086bf089c3e8835f09a719e4155875e897b134c150c7f305561a820a9c4cb05be083c15040dd805e054c25e80dd06150a863f987f105421ba218cc7df06321c0a2d8caf5173e282c5cb8645006618a21f0c0c907c1167e346883087c30f8413883150d720b7c0468c350faa1fc21f0c59f0b6216d422782df07c116d616f8769028516c62cf810104e205c42ce40ad80720b3c05645ab83d6089a2cfc4cb04e216c412685ab04e2132c2d884130b3d16c618a82df011a30d43fb85d90fe116be04685ab8d72169e1d384de8b3f1ae42cec13313de2eea099c13314d60e7c537435f8fa2089c1af4591844e0bbc16345878b0e30d42b8c7eb15f62ef410c8a108acf2bf45e2821914250186030838c8acb0cec2e842338fda1a8411987f286bf20ac1af4035806a0ee2052c3b9014a0e3a292c5510ae10eae08e881107561efa0c0c54f03010f863f887f30d420f8424944638f6e1fcc23186a085c70e841c982e287f7188c546428b85160fea27bc42d05ed0e9e3f983d90d410d7e1d3835e89a70e5427f44c3801a18ca25dc3d90d59128627b85ee831711e40c542e385c62a62231c1bd0755050e410882302861ab222acbf70b4e2c5a218c5910ee10ff63fb84630e050fee457858687d7115460b43d387f628c41fe8a36879f1b8c3ad803f0d5906e60dc83ab89a61caa1b8cc2d185e0ffc60f436988a6205214dc29b0bf10a760b1829c863b201c3a98ad507fe2b3204ac79d0d5a209c04a881c85ff0044124406b80d61c8a172c00b0bd90a4e3688a6884832db44348b768457017c1724229879e0f4c34840cb83760902044c0890456032c2c284ed09b20a4c1b18565085a18da0dfcb8914ce0e945c740cb845600c41b88209045208241b880cb045609340df40cb86e208ac0658209006208a62b386788197082404485850062021c29080b1024e31d435e80cb045205061b48722817302e41f540938282130a041c083097604040b1849c8113131c0448525012502260498581011208ac049850905822e445048b3511ea2bcc25384a085270dd42184243802e1c7a102c685063619da0ffc11d0e4d07a621582fe825b29cc1be89c88127090c04940c194222bec5de831d174d024e1b8822b03fe024c060812d037f00c4270826d040a194c14940c1806206fc060409383fe08ac01884e1001623d45048b35172219e43ae8761012607a2096c3ab001604b2102cb89166a2e4457984a7040912ee0b78cf487bb23d41af40c181821c8c39383dd0ce1105e1e983cf0cfd03062a380c0825b082427085c10b5e105c09681d2882f) (ReplayFast.packedGroup 6 0x106403a832d0a4a166203dc157099614fc04f86570d56106403d815f08c21b7c64c41578362055c26641b18c760322065c26b08d6032a0a9c7d1044e1c8a0a1cad315ae054c5678abd0286138c3f9416b899a09a40ed808682a72b3c569814300622af412d89dc82870dec4ee413f810e29a2099c38904b904160c3859c810b068c16c830e80af021c20980570162049c2664057805e021420980bb053a068c0b1816d02b201a4082852500ae0d6c26283750f0a1fcc35087ed0fe2002c0d84105805e021402e8413081e20d409f80bb053a068c37f816d099a04141fb8133058a30ec0db831703c2302a099c0bb053a068c017808500ba133408283f70902054c282858104a20dd439b82df09fd03fe2c0816a817f05bc209881f0c5902ee0348337017e0cf417a80bb0aaa065c217810102de127205fc28f057a006c0ef81cf03b200bc0e585c70c2615ac05f822301e502fe19f891712a20c244a2894b028603fc209894c81770fa403482bd003602fc19b802d026624b448a8927080a07542e383990c26247c46280bb0a622462099c28f0266077c2aa855b0a820cfc266863f00fe255c2aa855b0a821592099c5550ab615040ef833f02660a14041859f00fe11942de428580360e7c19f81df0aaa156c2a0813300160cf422c845b050a01fc3c7428585561c3437e82a30e3504ce34c84590265077e0e781d9044e073c0ec85bf0111043e05884968123148c1598090821b0bbc33a810d01621d2c08782df0641043e00585f509921c7a086c2ef0cea1b1408782e50219043e17787510cea0b7c3a5845907ae077c321810f0bea0c5412182b509b60d1411e82cd05090b96020874083bf19d43a583d7092505e608780310cc5043617787510ade1b1416f842f085a1d143a385b3021a1bac17e81c5062a0ad409c81791936077a16bc81100621a92164c58519690b1609c8c3b061508ae00e82f684070f540ff41cd803a08b209ec13d0455046e2b982eb054a0b2204ac6ad103a0f0404a40d98d5a0f5c41040a5814a0e22000c21901b2046c63080008093063c3eb819f06c20ebc02440b7960a02dc59d8bd317b2080c2538a19003e0dfc1b58b84816f0b140578b05170a2f645e58bd3016e0de453b8507073e0e4c5eb8bcf0c7a19840e642c594322f64162894105ae08b400e86a085af2c145ec8b85001611045e682131032214404c82e505ae19e2172c2c517b10b5e5828b8517b2084c005872302ae33bc13588fd17910b161bf8bd2856f0864322837710cd0a6628284ee852f0c8c37542798a8e282210ec805011108063b482e281cb03940d0403b807630e20dcc231052d06be03786a082ef0b1415b40f589e2035407a412385d20d42085c067099903ce16b82ec81db140c23a4019866a11fc0918c4b0031035e0c3800b03b2035c172879f0f221e8c3698c51035e042a06bc37501ae05dc36040358d8200d40fc40e78992019a068cb83140e086457840cd85a207ca062c547043a2852061c4f10941023e01c86b680b30c94062809f04010076064801d05be00c41f0829900b213340e1816f01ee187c3838593006203b41ca8375074d020e00587990f5d016e1e880e6803b032402d8083016201ec03f81c303f600c40c8861f0e0e03342c9809b01a203cc061844f0b2200c41e68191044e0b7c17a8c37072a007404782f306d103ce058814702e60f341ca81b9156e0d5457d40838062016c03f84cc80b70fcc13c82ef00b60f8429a80f30106089c0fc8191057e32641658131075909e602d83e107e600c41138191186e0bd464c82cb0039016e02d83e109fa089a02dc3f907e60f841988529032209e402d82270e1e07c21fcc3e107e60644113833105ea30dc13c81eb0c750fce01883e10999007616181fb0b560f345bd8a0b15662e8400e8af4875b00c40578367072a0eb2041c1c7190a020a1f0c03100cd0f6e5de8afb14221c845d8411785a2144c17a40e389f2045c07181a081d710a407543d380620e52072c41f01c9020e0c88082879b002c245425f84be09621a5c3cd0dda1c4c25987108287050c4014145869620bc0a24185806206121dfc44d18ad06ce37687590ebe23e40d9872287631b843a543ad962e3034513872117fd0c26409895081c70c2407143a78c3213fa18fc31f07e508763848517043a12d2148c4931021088628c882a836706cc24a410f85220882056c10f015a0b721d1c8c915fd0e160c384870e390e0e0f58266863f0c7c1c141a9830e1c7419f81a8820709a408143718016185a14ec087005e0a72171c2e315ee2ad42e98b7c85c715a41718b0086d311e43c4436588f21a9218dc3a309d50b8e2b484ab153d06de0db836885c30f041eb87f8820700bc08141b788a6114440740f981f206da148c2a50c21088633a82910d29036e081860501b508561708215147a085c4f642158442085459742b58e7e0c6c3a842ab8a8a1afa153c00b08790a5615a8834822315fc3c0407580ea0442145c00b199d04d609a817a84ff1e3c37a845d0f1104de26181370dad036e06d842680db01b4347427395fa09545a942718ad2293a120c69105561eba11fc2f3173508de2bf84690a4d08ce00587c6825f1c143c388030ffe15dc097422f84fe06ea032c065070a0e3a107ca430805081610283d507ae1a4a102c69107b2))) (q (q (ReplayFast.packedGroup 6 0xbdc13981b10831026e265802104d202c418d809b0ed213aa04dc46f07e901de01382f6809705f412c852f00160972023cafb156e075c5df4033879e032a010c0c9009a053c04e804b06ce026c058807f00620dd403b8bbd17622e9c508802104322bea010c021006602bc2ca8155008d026e0e1812b01620f4a00cc4c50031025e00583c2803313641c4809708860e340088c791896131c26c81870062006409283f70bbe0ce200cc4d9113a0d9c26d803109c2026c1fb85df08ce02cc113822d03f20b3400c40b383ea1f440ef409b95f62ef45d882b71421025e26384d918f20412041c1dd099901561b684fe8057015c0814027898e00c4078825309b6009c1778227106a07e2013c4c701e2061c44e84db0896094c2e78027005600b616681f2805700c463c87d102a618940ef81b7047d009e07884c7030e227426d844b0a3a173c63c80270fa2054c398802b04621d5418681b70c4900ae3e8803103be2d42013c4c701e2136c018883503e90056070802f196605640b18449013604540754003800600ac40d87c30736215a001c02b0f6a206c42b884b004e0e94424883b000600b42b6885d002a171c22f400388160ffc00180970f79005630a83e7002a1ef2016c36f06ae31741ae402b90ba00ac126802d0166020c41e883b10ae05242e185fb00aa1f0c63c808d00ce08b42d14083909600ac41d826f0f2a02cc41e807f049a120c10981d10b8617ec02a87c318ea08d42c7848f0ba100ae01680b309060364266802b18f231d442e808d091e020a015c7c310ae1ed4015840507fe102c42487bd1182000a015c0b3107a015430086150c06172c3da83e70f7a0e6442481b711821e54001802b18b220ea06cc02d0166217426680d918f2023438e40d98016021c2428483021d00b6059883d10ba002c42b80d9044a081c3e180551076180c01685cb03a60844426422581b2215c059883d04de20ec3ca802d18b2170c2fd80550f86126463c40d990ba215c059883d09c2120c112826f10761e540168c590b8617ec02a87c318f2023406c4225801600c424484830f4e02342db4207806231d42ef808681672174005826d009a120c103824104da1734059420784da081c42b884d06fa212a103c1870016120c1c8879e829b0b040a682ec8407061c0ff41dd8876077427741ff809a334a0fec03903ed0766026808c82ff061c143871c80f728245798b93003e10040ea8b8d0b8e05fc30984b6800f001c03d413d800e04f20e7c007045500ee003803a803b001c00e40ad800e02b2032c00700c900260038008839b001c24641b5800e08e20d6c00706b506ae00382c68073001c01c41a5800e0a520d0c00705cd031e00380c6832f001c2c94179800e0a020a0c007035503ae00381a081cb001c0724017833203ac00b858501621cdc47a8141170d005e0188199098a005c00586710e5a1c9c1eb82430bb1005e0cc8b87002e0664338872707ae07fa075c4cd016203ac0268185170e0c1439382030e5103ae26680b10ee61a1c1ee40d98e2e0b5a069c0eb072901b604f806c8197284406580310d5a03641e084991039032e50888230196032425d40cb81961334126830081972844506839f0726284c50781b718ea08dc41080d907aa00c441140bb941a0e8450840b3809a06d203bc187102e334c0af4071800e07340c2406d847a0a1c14181ed0ab214cc03b831080a301c403686f4809f0dd40af401b977a12945d84007800e006c48b833d0bc206b4003c04f000d006e0e781d9044e16fa003c01b000e0cdc1d088da800f014419e82f5039e001c253801b01a617142c58051040e0cfc28484b909c2019c1e640078036073c19d833f0176001c495804f111a0e6c4ca878d121e09d406580670062216c059869481970d044a7405198fa0cfc028863e800f001c4ac40bb800e256419d8563039e07642d0833f1256243c00582750eee0be415e893e809f01a40274051839e076404440078036001c05d83a50a2226da003c0bb00360cec00383a5136e14fc1994007937e073c00d892b11d6034c2e485ad03fa22e405d802703b2069419d8197067e102c0bc82250196039c487833504ea051c003805081772234027c0bb009d005620d840d07e2005423641f189e216a20f0c75b054a1ab20efc67907821d620c2c04d0309076e00586390e45022e045864a811f157c04741cb81760a720dbc26f04c506762638066809b00c4026412182420672004c02f001106ce1af822c836314a423b832d0475057e0af80310c31057e3e286a081d700c41fb40e381d6320a03dc01d05e10136071804d03620cfc03d80c9030e1064294815f003a07c417b415f8362013403d8157801608b40cc871e81c706c403d84cc80eb1084053404d8362013403a807b0192106429480e3113a14d40ab827d03ee0a7c17b81990e81055e13387d10365038e19f81cc80f709b4639407583620134266826b04da08f403a406380c62e7203ac5d103c9018e53483a51729016614b8750809b070c0ab84cb00b218ec0318247048a01341968c950826130a02cc1570996195c058807b00b214dc23b807505ce0a7c1e34075813e02c40e1827d01c610ca02cc1570996195c0e18075065a106402c407b82ae01ec0af4075813e055c26581c30a86149420c80750511057e0e18c8d0386) (ReplayFast.packedGroup 6 0x1561da84d90149014e07483c48097105c2b04047800a1332019c1e10065005e0c280170ee6182400581db059208a200bc7730c12061c00582c901e2047c1ac82f717de287c10f88ef0c1a0c5400b4039899a00c4049813e805304a4014402b8c761fd412e402985be0bb4160850504a1008624e84328027070c2dc844902fa03ec09a400f89660aa450a850909660aa402181a7037a13942a4811a8007000c1c04005801e08b4002400f898a004c197800f004202c4119853f05360e1a012c53f0b39004e007801302fa113c16f802101621314033829b04c208cc1b4400f898a009400982df000a00840588067005600a42a8853d001e00e4023828707160a6c1d540478c7610641448c37076d00e61c282f4805700842628067002602c4296814708de11dc13483f5053608cc02340298042131403380130052003c2a08ca30a5231d420c817f0c4900a601084c500ce004c058852d028e08cc0b5829b16fe2efc55b8491174d00962628021099608cc00282ef00260084058852d028e009414d8ba7008e2efc55b84910b350096012851300260084058802702fa06d400c84d907ee092a012c51309960084058838b05be113c0d08369099e0d940378025004e13641708a6e804b0a6c395829b0521004e00280210162004c012832d02ca056c29e853902f203ac12780eb01ce0b7c1778227007206ac08c87c10a060a6c0d48131035a0152012c02101ce0b7c058802b098a0a6c13082330699004e01080e70346072c009857d09da061c26c80528027068c073802103960654009806100ca02ac237871d0b39004e01081a301ce072c119825c800b00842658005004a068c0e584cb0052012c00980210a8e02ec4e4405380c20972025c0210ee6061c01fc0f105ed00a600984cb09f6008404d84cb0026008413c4025800a132c01080530996008404d802900260014265802101620bc417b8505009600fc0da802480970b7c2278368804b0bdc284852d047614a41a48547142e278c50389c9004a030a01fc03f0a4900a600984cb004202c427d809b0d121e244e5811c8027132c00280130052012c196816d02ca056c0da834900be03ac212807b0492168416a813c80f71aec14381cd01e5017e025832d000a0d240b680130996068c02f814d0d75017e02f82488097004c2658005004201ec02581a30396068c12c82d300be06ec124827b076e037c15f82db05d901ee0ac813904bd012e00284cb0042012c029c02f02c6015c063404b8026001401482d300a6059c0c0804a80a702c40bd814101d61b5c29b853b034210943ed8177086900a600984cb000a008405880290a4a15d423b816704b208bc09b82470e1e313c04140298aba004c2658005065a05b40b880290d76012e27782ec8053002c64981e280270014009855d0aa21564014832d02ca056c01f81a30096068c2ae82f106920b72025c21b039900fe002815b02ca03ac17882cf02e20bdc17880210fa20432014c0130aa2002c265800500421494651857504b21dec12e4013898a0bdc00282f10a0a06d401080b10026058c14d826080270bdc1788505034206d42658005004200ac2a18258800b00fc29e80050026012c005803f065a132c01080b10a5a051c014807b0122066c12284c5013a157427984dd05ba014c3278046813b09240088539036a0a7c2d086b705da06fa048c53f007d01ee0148005002600fc025853f054e025c16180230096002c01f832d062a02c429681470e961cfc21f85e30bba027404881f108120ec2014c00500260b0c025800b007e0cb426581470fa200a42798097054e14fc0118567081207c40cc82cd01a100a600987d100520b440cc4029836a00fa002c04b007e0cb42658021016205a40ae807b000a00a401c855d0ab207d42688198805300140588021099600fc196804b02d201ec0ae8419098a06d40e6808f011a30d410a40058096002c00980b1007e0cb40b9806905860c5429681470e961cfc0e08579087e178c2ee809d01221da4005802902862a7c46286410c8e033c2e5800503a900a600580d500520d54580402983e200a41454091816e2abc5788b810812197c1aa85c70122163204ec32d0e7e0c54156864f18d618843a4407b8fa201a418a874b0cea1cfc03d81c105721314397868709ae1d32009c04b007e0c5401080b1013a004c034816902ba07f43e8807b899e002c3a58675087e17ac2f485a50c5e0ca4106874309b21d32009c4cb007e14fc04e804b00160cb42968147016601ec0fb84f30046004c04b82a70576102407a868a80f7012c005852d0fa20bc4160807b1726102455840b38016051c55d8afd178e29c4193825717822d4c32784f305e203cc5c7409d809600fc19684cb004202c4276809d0fa20ae43a586750e9a1cfc0dc872e813b07cc0fb82ff068d012e2658021013600fc18a84cb004202c43448789087e17ac31380b10f120f5c084403f8096132c01080b109f6027403480b30d121c7c3c486cf18da00fc2f58a090b4a0bdc0138205017902ce010809a813b132c02584fb004202c40be844f06d2026e26287728097012c16f82ed05320b02025c00b004202c404d804b080e1b743a286a310020f5c091404b8136113c02584cb013a0bdc00b409d89960084134857b194607a204dc04b0016026c23b8b8f173a)) (q (ReplayFast.packedGroup 6 0x39420e822d0109000601188cb08060c74295807b000e000200ac0050111004e01880110012017c06984d9077202a4052851b000a02240fc80ff07d90046008800906e90046006800280130014004821c801f00a40ba40098012001400788190111003e262800500ea02640538267084630f416c8499000a131c09880170606000c44e87cf07c6010a005c00b03b2002c00782028017002c01883cc801700c4005800d0022139c02d4011801a002c1dd83d100621fea006c00d009a00340af8203011a003e64280d30015003615084c70091002e0648cf300162c5c001807f0ae2041c0c8815f00c2003a005c00d001633cc00680af049a0044606844117fe000c0268099101a057a008c00900fe132c02c400f82be23f419583a8801b00146798a1f144e0d04001400b8422000a004c0050459000610c801f03aa17142c584bf0122143c05a80010285001e3eb82af0c620f0424f400580260674002806d0055001600d8005033a00240368007001d00260ce800f006220d4008400785be1e14018836d06ce126400a4005803601f4005800500da0034007803103f600240038373012e008427a8024801306740078031001a002400e826902a2089a00ec06d001a003c01881fb06e6020c04b82a708160074012c1af04e10026036889d001100761bc80028013006c03e800b000a0034007806d028e00c40fd820105c606bc27a800916ae2c040db825505f5006e006800f0026009c17780110a01004e0ce8013001e136c00d8289006e32d401d83750091006e009800f001a07ac26d80a3033a00c465a87c10592035c01d4013801a0e0c183800e80230044006819d044e00f4009838d06ea012412e4013801a003c11381ed03de136401a400b833a003c262801300360ce418f81e5063e0b7c005827f0561006e2ab800e8027003c1c88187113a02e419c8038801f003c009806704660272007c10b0026006c00e842f001d0076085801b033a004c11b80b1010e0404119866b001204ba00dc19d021602c400980870036061c012401b821606d40068117044d004e00e800c801f044429484710a4a019c058800d010e011c17a800f03d60ae2007c71d00c500360068067002e011400d80130162003c44e8092801f003c022801b002610bc0588087002e2274019800901fa0372007c01b002602c40228087002e003c238859c801f005c022800d018a006c00980b1010e0b7c016889d001e024c539834b0bce03ba016c0870082051402889d48027004c006806680271334006c4c7002e006c2c28045093200343e88cb5113a015a006c4c7001a099400d800d0b0a071401f8559011e0584093400d898e005c006801b0b0a01140018cb50a3a13b401681f500e6019441a82590a8e27241cb8a0e801b00bc2638045003602c423985850a42071427b82f707de004c006865d06c60dd404a87cf014100be01784c900361f4402c804e805f005c022889d010e005c04986a711f200ba00dc01b0096000c03380168037012c263801a8097034c022829b09b200fa022c03100ce0112023c2cb0a520c7a022c045002e013401880c90322000c0348047113a012c2ac83110da20a343a687230eaa09dc3988c85011a0f22025c017019222740238045015e012c3e888f914162bd43cb8b36809707fc10540458062133406481b7008a03dc29e8539036a012c0c880170062023c44e861f00061f440cb83c88097005c0268195050e000c06687d1008501160648047032206dc2a881890662156400b804d06260bc416687d10006010e0258031044101061e78041008a010c33340418cfa0104365404f901a1264018805d0d5231e424c824d009e0d9c090405d8592057c0f2405783be057c001403b8b0a01c2017ca69051a01aa007c6e70cca1b2400786e48043020c096806f04ae060a006c42f071e0174006401580fa1a243c486590f0900265238a75081629aa003c007001205bc0b180150a2a008200ac013086a02c40854013804e10da003c00700ae03e4033822700ed001e0b6816f02b201fc00981a50226001a004c009002a10ac0e78056802b05b40b7815902c600bc1ef807900760054075801d013e0d0c003407982060026017856b001210b417a802f08520f7c216807f02c6056404080eb00f205bc27c814b100a126404d400980f202ac2158009088e0bd2055c16302b202040758079005e0f7c21d80ed0156063433440ab85de089c0d9827b0275026e21d849d0a9e10dc1ef82f505ee036c0c581eb01360ecc31f8624813b0a6c001409183ce2a52047c08f012100ee0c9803a808f01fc023409b815a0f2a048c4d10399020e00583a28077068c01d407b88060c7410b852a80e71a7c12240478062011a038c0d3000501be57b89e306fa2bfa036c19d00d9013e24c82c906ce013a036c15700e201b40c380f1046501b61f5837080cb136c26c83bd071900360068011098601ca030c31500da0c6202fc29b076a0fda024c00b0f09006e00b800380062adc5df8ba708160302001c01b00be08b411384ad0d862efc5bf84f10005006e2b8889d0e81000e5088bbd15f612a42e2858b0b92165c2e18589003e07242b8805f07ca2ec400d83db069e0ddc0c7819f0fae128c024850b0a1a1354260800280bf284457d8bbd09522ef45df8bb9142217242fb8353174d) (q (ReplayFast.packedGroup 3 0x2e1ec800a800f001c2fa400b8cf2001e002800b001a001c1ea83d10fe1002e018800d000e016c005400d845a00340e3808a801b082411184e7006213a4003400b80021fca004c0010e99001e00580028003131c0048375002616140188001010e001c27680310126021c0068009001e0e7400c82350525003e006825c800f0034099800900a9000600985850012148400080a509b20e22000c0310026049c0048005076a000405f800e800300140098473006202c40048375012a00542c285210002009c134843707ea0efc1074001800a004c0088473006202c40048375012a161429084e1038a000402983ef01c6) (ReplayFast.packedGroup 1 0x2822d0332001c00180050001000e44e800b0005001e1168199001100061168001000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18104 : (runProg 6 (evenMask 217) (s18104,get4 s18104 0) p18104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s18104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5568 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R (R Z6783 u68 68) u98 98),Z973,Z973⟩,⟨Z2145,Z7701,Z2145,Z2145⟩,Z3666⟩,⟨⟨Z290,Z6067,Z290,Z290⟩,⟨Z1174,(R Z6979 u116 116),Z1174,Z1174⟩,(R Z2400 u102 102),Z4781⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6292 u122 122),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1471 u31 31),(R (R (R Z7214 u82 82) u88 88) u122 122),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u63 Z3025 63),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u15 Z728 15),Z6587,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z7497 u88 88),Z1871,Z1871⟩,(R u127 Z3295 127),Z5326⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5770 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R Z6826 u68 68) u116 116),Z990,Z990⟩,⟨(R u108 Z2223 108),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3759⟩,⟨⟨(R u79 Z335 79),(R Z6132 u98 98),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1197 32),(R Z7042 u82 82),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u49 Z2515 49),(R (R (R Z4816 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z588 u44 44),(R Z6371 u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1515 32),(R (R Z7248 u82 82) u98 98),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u63 Z3128 63),Z5195⟩,⟨⟨(R u79 Z750 79),(R Z6639 u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1937 38),(R (R Z7521 u88 88) u122 122),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3394,(R Z5379 u100 100)⟩⟩,⟨⟨⟨Z159,(R Z5968 u68 68),Z159,Z159⟩,⟨Z1063,(R (R Z6873 u68 68) u122 122),Z1063,Z1063⟩,Z2319,Z3842⟩,⟨⟨Z378,(R Z6174 u82 82),Z378,Z378⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z7106 u122 122),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R u49 Z2717 49),(R Z4920 u76 76)⟩,⟨⟨(R u79 Z658 79),(R Z6446 u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1617 32),(R Z7340 u116 116),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z3226 u122 122),(R (R (R Z5225 u26 26) u90 90) u100 100)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z6707 u116 116) u122 122),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z2034 38),(R Z7553 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3467,(R (R Z5428 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6027 u68 68) u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,Z6935,Z1093,Z1093⟩,(R u38 Z2366 38),(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R u65 Z441 65),(R Z6210 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1399 32),(R (R Z7185 u82 82) u116 116),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2859,(R Z4989 u76 76)⟩,⟨⟨Z707,(R Z6536 u98 98),Z707,Z707⟩,⟨Z1789,Z7435,Z1789,Z1789⟩,(R u127 Z3260 127),(R Z5275 u100 100)⟩,⟨⟨Z934,(R (R Z6749 u68 68) u82 82),Z934,Z934⟩,⟨Z2050,(R Z7640 u116 116),Z2050,Z2050⟩,Z3613,(R (R Z5524 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5575 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R (R Z6794 u68 68) u88 88),Z978,Z978⟩,⟨Z2155,(R Z7712 u104 104),Z2155,Z2155⟩,Z3684⟩,⟨⟨(R Z298 u102 102),Z6087,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),Z6986,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨Z512,(R Z6310 u98 98),Z512,Z512⟩,⟨Z1490,(R (R Z7228 u82 82) u98 98),Z1490,Z1490⟩,Z3071,(R (R Z5113 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),(R Z6600 u122 122),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z7502 u88 88) u98 98),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,Z3318,(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5783 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z6835 u68 68),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R u108 Z2269 108),(R (R Z7779 u104 104) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3763⟩,⟨⟨(R u79 Z344 79),Z6140,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1201,(R (R Z7052 u82 82) u122 122),Z1201,Z1201⟩,(R u49 Z2610 49),(R (R Z4824 u26 26) u90 90)⟩,⟨⟨(R u15 Z619 15),(R Z6387 u88 88),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1534,(R (R (R Z7256 u82 82) u98 98) u122 122),Z1534,Z1534⟩,(R u127 Z3154 127),Z5205⟩,⟨⟨(R u79 Z755 79),(R (R Z6644 u104 104) u116 116),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R Z7525 u88 88) u98 98),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,Z3412,Z5394⟩⟩,⟨⟨⟨Z165,(R Z5982 u68 68),Z165,Z165⟩,⟨(R (R Z1074 u81 81) u117 117),Z6890,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,Z2344,Z3860⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z6186 u82 82),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1356,(R Z7118 u98 98),Z1356,Z1356⟩,(R u118 Z2794 118),(R (R Z4927 u76 76) u100 100)⟩,⟨⟨Z677,(R Z6466 u104 104),Z677,Z677⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z7399 u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u63 Z3241 63),(R (R Z5230 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6717 u68 68) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,(R Z7587 u122 122),Z2038,Z2038⟩,Z3495,(R Z5470 u100 100)⟩⟩,⟨⟨⟨Z247,Z6032,Z247,Z247⟩,⟨Z1110,(R Z6948 u88 88),Z1110,Z1110⟩,Z2377,(R Z4747 u76 76)⟩,⟨⟨(R u65 Z450 65),(R Z6219 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1411 32),(R (R Z7192 u82 82) u98 98),(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R Z2883 u54 54),Z5057⟩,⟨⟨Z711,(R (R Z6544 u98 98) u104 104),Z711,Z711⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z7443 u122 122),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩,(R u63 Z3265 63),Z5295⟩,⟨⟨Z940,(R (R (R Z6754 u68 68) u82 82) u98 98),Z940,Z940⟩,⟨Z2105,(R (R Z7649 u98 98) u116 116),Z2105,Z2105⟩,Z3617,(R (R Z5530 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5581 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R (R Z6799 u68 68) u88 88) u104 104),Z982,Z982⟩,⟨Z2169,Z7719,Z2169,Z2169⟩,Z3696⟩,⟨⟨(R u15 Z305 15),(R Z6098 u122 122),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u32 Z1187 32),(R (R Z6994 u98 98) u104 104),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u127 (R u79 Z2447 79) 127),Z4795⟩,⟨⟨(R u79 Z551 79),(R Z6346 u122 122),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z7238 u82 82) u98 98),Z1497,Z1497⟩,(R Z3096 u44 44),(R Z5154 u100 100)⟩,⟨⟨(R u79 Z742 79),Z6615,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7509 u88 88) u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3335,(R Z5342 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5870,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R (R Z6842 u68 68) u98 98),Z1025,Z1025⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7841 u116 116) u122 122),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3793⟩,⟨⟨Z359,Z6146,Z359,Z359⟩,⟨Z1248,(R Z7083 u88 88),Z1248,Z1248⟩,Z2664,(R Z4865 u100 100)⟩,⟨⟨(R u15 Z630 15),Z6402,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z7277 u82 82) u104 104) u122 122),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z3196,(R Z5212 u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z6663 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R (R Z7532 u88 88) u104 104),Z2002,Z2002⟩,Z3433,Z5415⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5994 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1078,(R Z6905 u82 82),Z1078,Z1078⟩,(R u38 Z2350 38),Z3873⟩,⟨⟨Z406,(R (R Z6196 u82 82) u98 98),Z406,Z406⟩,⟨Z1376,(R Z7138 u104 104),Z1376,Z1376⟩,(R u63 Z2814 63),(R Z4939 u76 76)⟩,⟨⟨Z690,(R Z6490 u122 122),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7404 u88 88) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3250 127),(R (R Z5234 u26 26) u90 90)⟩,⟨⟨(R (R Z886 u26 26) u50 50),(R Z6722 u68 68),(R (R Z886 u26 26) u50 50),(R (R Z886 u26 26) u50 50)⟩,⟨(R u38 Z2042 38),(R Z7614 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3527,Z5505⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6042,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z6955 u88 88),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2386,Z4768⟩,⟨⟨(R Z482 u26 26),(R (R Z6231 u82 82) u122 122),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z7202 u82 82) u88 88),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u49 Z2921 49),Z5071⟩,⟨⟨Z716,(R (R Z6558 u98 98) u116 116),Z716,Z716⟩,⟨Z1822,(R Z7458 u116 116),Z1822,Z1822⟩,(R u63 Z3270 63),Z5311⟩,⟨⟨Z960,(R (R (R Z6761 u68 68) u82 82) u116 116),Z960,Z960⟩,⟨(R Z2131 u97 97),(R Z7677 u122 122),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3632,(R (R (R Z5547 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5586 u26 26) u90 90),Z35,Z35⟩,⟨Z986,(R (R Z6817 u68 68) u122 122),Z986,Z986⟩,⟨(R Z2212 u44 44),(R (R Z7731 u116 116) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3733⟩,⟨⟨(R u15 Z320 15),(R Z6114 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1193 32),Z7010,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2479 u44 44),Z4809⟩,⟨⟨(R Z562 u76 76),(R Z6358 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1503 32),(R Z7242 u82 82),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z3124,Z5190⟩,⟨⟨(R u79 Z746 79),(R Z6620 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1929 38),(R Z7514 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3359,Z5356⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5960 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z6849 u68 68) u104 104),Z1038,Z1038⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3826⟩,⟨⟨Z372,(R Z6158 u116 116),Z372,Z372⟩,⟨Z1273,(R Z7089 u88 88),Z1273,Z1273⟩,(R Z2669 u50 50),Z4898⟩,⟨⟨(R u79 Z647 79),(R Z6422 u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7317 u88 88) u116 116),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u118 Z3212 118),Z5220⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6691 u116 116),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z2028 u104 104),(R (R Z7546 u88 88) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3452,(R (R Z5423 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6008 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1084,Z6920,Z1084,Z1084⟩,(R u38 Z2362 38),Z3879⟩,⟨⟨(R u1 Z426 1),(R Z6203 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z7174 u82 82) u88 88),Z1390,Z1390⟩,(R u127 Z2840 127),(R (R (R Z4966 u26 26) u76 76) u90 90)⟩,⟨⟨Z702,(R Z6522 u116 116),Z702,Z702⟩,⟨Z1770,Z7412,Z1770,Z1770⟩,(R u127 Z3254 127),(R Z5269 u100 100)⟩,⟨⟨Z917,(R (R Z6738 u68 68) u98 98),Z917,Z917⟩,⟨(R u38 Z2046 38),(R (R Z7631 u116 116) u122 122),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3553,(R (R Z5514 u26 26) u90 90)⟩⟩,⟨⟨⟨Z281,Z6058,Z281,Z281⟩,⟨(R Z1154 u31 31),Z6971,(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R Z2395 u102 102),(R Z4774 u100 100)⟩,⟨⟨Z492,Z6246,Z492,Z492⟩,⟨Z1452,(R (R Z7206 u82 82) u88 88),Z1452,Z1452⟩,(R (R Z2989 u26 26) u50 50),(R Z5092 u100 100)⟩,⟨⟨Z720,(R (R Z6567 u98 98) u122 122),Z720,Z720⟩,⟨Z1830,(R Z7489 u88 88),Z1830,Z1830⟩,(R u63 (R u32 Z3274 32) 63),(R Z5317 u100 100)⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R (R Z6772 u68 68) u104 104),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2136,(R Z7693 u98 98),Z2136,Z2136⟩,Z3641,(R (R Z5562 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5569 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z6784 u68 68),Z974,Z974⟩,⟨Z2146,(R Z7702 u116 116),Z2146,Z2146⟩,Z3670⟩,⟨⟨(R Z295 u102 102),Z6071,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R Z6982 u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z4782⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6294 u88 88),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R Z7216 u82 82),Z1478,Z1478⟩,(R u127 Z3050 127),(R (R (R Z5105 u26 26) u90 90) u100 100)⟩,⟨⟨(R u15 Z730 15),(R Z6590 u116 116),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1873 38),(R (R Z7498 u88 88) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3296 127),(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5771 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z6829 u68 68) u98 98),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u108 Z2224 108),(R (R Z7756 u98 98) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3760⟩,⟨⟨(R u79 Z340 79),Z6134,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1198,(R (R Z7043 u82 82) u98 98),Z1198,Z1198⟩,(R (R u49 Z2524 49) u50 50),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R Z590 u44 44),(R (R Z6375 u88 88) u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1516 32),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u63 Z3137 63),(R Z5198 u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z6640 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1939 38),(R (R Z7522 u88 88) u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3395,(R Z5380 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5970 u68 68),Z160,Z160⟩,⟨(R Z1070 u81 81),(R (R Z6880 u68 68) u122 122),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2326,Z3847⟩,⟨⟨Z379,(R (R Z6178 u82 82) u88 88),Z379,Z379⟩,⟨Z1341,(R Z7108 u98 98),Z1341,Z1341⟩,(R u49 Z2719 49),(R Z4921 u76 76)⟩,⟨⟨(R u79 Z659 79),(R Z6447 u122 122),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z7350 u116 116),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u63 Z3232 63),(R (R Z5227 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z6713 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2035,(R (R Z7556 u88 88) u122 122),Z2035,Z2035⟩,Z3488,(R (R Z5429 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6028 u68 68) u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1100 u54 54),(R Z6939 u104 104),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2367,(R Z4735 u76 76)⟩,⟨⟨(R u65 Z446 65),(R Z6211 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1400 32),(R (R Z7188 u82 82) u88 88),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2878,(R (R Z5014 u76 76) u100 100)⟩,⟨⟨Z708,(R Z6538 u98 98),Z708,Z708⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z7436,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,(R u127 Z3261 127),(R Z5276 u100 100)⟩,⟨⟨Z935,(R (R (R Z6750 u68 68) u82 82) u88 88),Z935,Z935⟩,⟨Z2055,(R Z7644 u98 98),Z2055,Z2055⟩,Z3614,(R (R Z5525 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5577 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R (R Z6795 u68 68) u88 88),Z979,Z979⟩,⟨Z2156,(R Z7714 u104 104),Z2156,Z2156⟩,Z3689⟩,⟨⟨(R Z299 u102 102),Z6088,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1181,(R Z6989 u116 116),Z1181,Z1181⟩,(R u127 (R u79 Z2437 79) 127),(R Z4789 u100 100)⟩,⟨⟨(R u15 Z518 15),(R Z6323 u104 104),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,(R (R Z7231 u82 82) u104 104),Z1494,Z1494⟩,Z3073,(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R u15 Z737 15),(R Z6603 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7505 u88 88) u104 104),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3320,(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5786 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z6836 u68 68) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2271 108),(R Z7799 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3764⟩,⟨⟨(R u79 Z346 79),(R Z6142 u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1202 32),(R Z7068 u88 88),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2655,(R Z4860 u100 100)⟩,⟨⟨(R u15 Z620 15),(R (R Z6390 u88 88) u116 116),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1535,(R (R Z7258 u82 82) u104 104),Z1535,Z1535⟩,(R u127 Z3166 127),Z5206⟩,⟨⟨(R u79 Z757 79),(R (R Z6650 u104 104) u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R (R Z7527 u88 88) u98 98),Z1977,Z1977⟩,Z3417,Z5396⟩⟩,⟨⟨⟨Z166,(R (R Z5990 u68 68) u98 98),Z166,Z166⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z6901 u82 82),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,Z2345,Z3861⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z6190 u82 82),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1366 u31 31),(R (R Z7130 u98 98) u104 104),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u118 (R u114 Z2797 114) 118),(R Z4930 u76 76)⟩,⟨⟨Z683,Z6470,Z683,Z683⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z7400 u88 88),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z5231 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6719 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R (R Z7596 u98 98) u122 122),Z2039,Z2039⟩,Z3496,(R Z5471 u100 100)⟩⟩,⟨⟨⟨Z261,(R Z6034 u82 82),Z261,Z261⟩,⟨(R u118 Z1111 118),(R (R Z6949 u88 88) u98 98),(R u118 Z1111 118),(R u118 Z1111 118)⟩,Z2378,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u65 Z452 65),(R (R Z6222 u82 82) u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1412 32),(R Z7193 u82 82),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R Z2885 u54 54),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨Z712,(R Z6548 u98 98),Z712,Z712⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7444 u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u63 Z3266 63),Z5296⟩,⟨⟨Z948,(R (R Z6755 u68 68) u82 82),Z948,Z948⟩,⟨Z2108,(R (R Z7651 u98 98) u122 122),Z2108,Z2108⟩,Z3618,(R (R Z5531 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5582 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R (R Z6802 u68 68) u88 88),Z983,Z983⟩,⟨(R u108 Z2175 108),(R Z7720 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3697⟩,⟨⟨(R u15 Z308 15),(R Z6099 u122 122),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1190 32),(R (R Z6998 u98 98) u116 116),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R Z2476 u44 44),Z4796⟩,⟨⟨(R u79 Z555 79),(R Z6347 u122 122),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z7239 u82 82),Z1499,Z1499⟩,(R u108 Z3107 108),(R Z5155 u100 100)⟩,⟨⟨(R u79 Z743 79),Z6616,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1925 38),(R (R Z7511 u88 88) u122 122),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3351,Z5345⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5951 u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R (R Z6844 u68 68) u98 98),Z1031,Z1031⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3794⟩,⟨⟨Z365,Z6147,Z365,Z365⟩,⟨Z1254,(R Z7084 u88 88),Z1254,Z1254⟩,Z2665,(R Z4866 u100 100)⟩,⟨⟨(R u15 Z634 15),Z6406,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7282 u82 82) u122 122),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R Z3201 u54 54),Z5214⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6670 u122 122),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2016,(R (R Z7536 u88 88) u116 116),Z2016,Z2016⟩,Z3434,(R (R Z5418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5996 u68 68),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1079,(R Z6906 u82 82),Z1079,Z1079⟩,(R u38 Z2356 38),Z3874⟩,⟨⟨(R u1 Z408 1),(R Z6198 u82 82),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z7157 u104 104) u122 122),Z1382,Z1382⟩,(R u63 Z2815 63),(R (R Z4942 u76 76) u100 100)⟩,⟨⟨Z694,(R Z6494 u98 98),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7407 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3251 127),Z5245⟩,⟨⟨(R Z887 u50 50),(R (R Z6724 u68 68) u104 104),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u38 Z2043 38),(R (R Z7617 u104 104) u122 122),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3528,Z5507⟩⟩,⟨⟨⟨Z268,Z6043,Z268,Z268⟩,⟨Z1129,(R (R Z6956 u88 88) u116 116),Z1129,Z1129⟩,Z2387,Z4769⟩,⟨⟨(R Z483 u26 26),(R (R Z6232 u82 82) u122 122),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z7203 u82 82) u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u49 Z2932 49),Z5073⟩,⟨⟨Z717,(R (R Z6559 u98 98) u116 116),Z717,Z717⟩,⟨Z1824,(R Z7468 u104 104),Z1824,Z1824⟩,(R u63 (R u32 Z3271 32) 63),Z5312⟩,⟨⟨(R (R Z965 u81 81) u115 115),(R (R Z6765 u68 68) u88 88),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7688 u98 98),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3633,(R (R (R Z5548 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,(R Z6818 u68 68),Z987,Z987⟩,⟨(R u108 Z2217 108),(R (R Z7734 u98 98) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3739⟩,⟨⟨(R u79 Z328 79),Z6118,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1194,(R Z7015 u122 122),Z1194,Z1194⟩,(R u108 Z2492 108),Z4810⟩,⟨⟨Z579,(R (R Z6362 u88 88) u98 98),Z579,Z579⟩,⟨(R u32 Z1504 32),(R Z7244 u82 82),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u63 Z3125 63),Z5191⟩,⟨⟨(R u79 Z747 79),(R Z6626 u122 122),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1931 38),(R (R Z7515 u88 88) u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3378,(R Z5374 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5962 u68 68) u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R (R Z6853 u68 68) u116 116),Z1046,Z1046⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3829⟩,⟨⟨Z374,(R Z6166 u122 122),Z374,Z374⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7091 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R Z2670 u50 50),Z4901⟩,⟨⟨(R u79 Z648 79),Z6426,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7331 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u118 Z3217 118),Z5221⟩,⟨⟨(R u15 Z765 15),(R Z6698 u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2031 38),(R (R Z7548 u88 88) u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3454,(R (R Z5424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6018 u68 68) u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1087,(R Z6929 u116 116),Z1087,Z1087⟩,(R u38 Z2363 38),Z3880⟩,⟨⟨(R u65 Z434 65),(R (R Z6206 u82 82) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z7176 u82 82),Z1392,Z1392⟩,(R u127 Z2841 127),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100)⟩,⟨⟨Z703,(R Z6530 u122 122),Z703,Z703⟩,⟨Z1784,Z7423,Z1784,Z1784⟩,(R u127 Z3256 127),(R Z5270 u100 100)⟩,⟨⟨Z922,(R Z6742 u68 68),Z922,Z922⟩,⟨Z2047,(R Z7633 u98 98),Z2047,Z2047⟩,Z3579,(R (R Z5519 u26 26) u90 90)⟩⟩,⟨⟨⟨Z284,Z6059,Z284,Z284⟩,⟨Z1167,(R Z6972 u98 98),Z1167,Z1167⟩,(R Z2396 u102 102),Z4776⟩,⟨⟨Z503,(R Z6256 u98 98),Z503,Z503⟩,⟨Z1464,(R (R (R Z7208 u82 82) u88 88) u104 104),Z1464,Z1464⟩,(R (R Z2990 u26 26) u50 50),Z5098⟩,⟨⟨Z721,(R Z6575 u104 104),Z721,Z721⟩,⟨Z1831,(R Z7490 u88 88),Z1831,Z1831⟩,(R u127 Z3291 127),Z5320⟩,⟨⟨Z970,(R (R Z6776 u68 68) u116 116),Z970,Z970⟩,⟨Z2141,(R (R Z7694 u98 98) u116 116),Z2141,Z2141⟩,Z3642,(R (R Z5563 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5570 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R (R Z6790 u68 68) u116 116),Z976,Z976⟩,⟨Z2153,(R Z7709 u116 116),Z2153,Z2153⟩,Z3672⟩,⟨⟨(R Z296 u102 102),(R Z6075 u104 104),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),Z6983,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z4783⟩,⟨⟨(R Z510 u90 90),Z6298,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1481,(R (R Z7226 u82 82) u122 122),Z1481,Z1481⟩,(R u127 Z3051 127),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z6598 u122 122),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1874 38),(R (R Z7500 u88 88) u122 122),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3298 127),(R (R (R Z5330 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5772 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6830 u68 68),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2225 108),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3761⟩,⟨⟨(R u79 Z341 79),Z6138,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1199 32),(R (R Z7046 u82 82) u104 104),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u49 Z2597 49),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨(R Z591 u44 44),(R Z6379 u88 88),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1520,(R (R Z7251 u82 82) u98 98),Z1520,Z1520⟩,(R u63 Z3140 63),Z5200⟩,⟨⟨(R u79 Z752 79),(R (R Z6642 u104 104) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1942 38),(R (R Z7523 u88 88) u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3397,(R Z5381 u100 100)⟩⟩,⟨⟨⟨Z161,(R (R Z5974 u68 68) u88 88),Z161,Z161⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z6884 u82 82),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,Z2329,Z3848⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z6182 u82 82),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1343,Z7112,Z1343,Z1343⟩,(R u118 (R u114 Z2790 114) 118),(R (R (R Z4923 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z660 79),Z6450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z7380 u104 104) u116 116),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u63 Z3234 63),(R (R Z5228 u26 26) u90 90)⟩,⟨⟨(R u79 Z788 79),(R (R Z6714 u68 68) u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2036,(R (R Z7561 u88 88) u116 116),Z2036,Z2036⟩,Z3489,Z5436⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6030,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1101 u54 54),(R Z6946 u88 88),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u38 Z2368 38),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R u65 Z447 65),(R Z6212 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1401 32),(R Z7190 u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2881 u54 54),(R (R Z5018 u76 76) u100 100)⟩,⟨⟨Z709,(R Z6540 u98 98),Z709,Z709⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7437 u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z3263 127),Z5288⟩,⟨⟨Z938,(R (R Z6752 u68 68) u82 82),Z938,Z938⟩,⟨Z2083,(R (R Z7645 u98 98) u104 104),Z2083,Z2083⟩,Z3615,(R (R Z5527 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5579 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z6796 u68 68) u88 88) u98 98),Z980,Z980⟩,⟨(R u108 Z2163 108),(R (R Z7715 u104 104) u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3690⟩,⟨⟨Z300,(R Z6090 u116 116),Z300,Z300⟩,⟨(R u32 Z1184 32),(R Z6991 u122 122),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u127 (R u79 Z2443 79) 127),Z4791⟩,⟨⟨(R u15 Z519 15),Z6335,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,(R Z7234 u82 82),Z1495,Z1495⟩,Z3082,Z5126⟩,⟨⟨(R u15 Z739 15),(R Z6604 u104 104),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z7506 u88 88),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,Z3324,(R (R Z5338 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R Z6839 u68 68) u98 98),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2274 108),(R Z7819 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3765⟩,⟨⟨Z349,(R Z6143 u104 104),Z349,Z349⟩,⟨Z1235,Z7071,Z1235,Z1235⟩,Z2656,(R Z4861 u100 100)⟩,⟨⟨(R u15 Z621 15),(R (R Z6398 u88 88) u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R (R Z7262 u82 82) u116 116),Z1536,Z1536⟩,Z3177,Z5207⟩,⟨⟨Z758,(R (R Z6651 u104 104) u122 122),Z758,Z758⟩,⟨Z1978,(R (R (R Z7528 u88 88) u98 98) u116 116),Z1978,Z1978⟩,Z3418,Z5408⟩⟩,⟨⟨⟨Z167,(R (R Z5991 u68 68) u98 98),Z167,Z167⟩,⟨Z1076,(R Z6902 u82 82),Z1076,Z1076⟩,Z2347,Z3866⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z6194 u82 82) u98 98),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1369,(R (R Z7134 u98 98) u116 116),Z1369,Z1369⟩,(R u118 (R (R Z2803 u102 102) u117 117) 118),(R Z4935 u76 76)⟩,⟨⟨Z688,Z6478,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7401 u88 88) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3248 127),(R (R Z5232 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6720 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R Z7604 u122 122),Z2040,Z2040⟩,Z3498,(R Z5472 u100 100)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z6035 u82 82),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u118 Z1112 118),(R Z6951 u88 88),(R u118 Z1112 118),(R u118 Z1112 118)⟩,Z2381,(R Z4758 u100 100)⟩,⟨⟨Z459,(R (R Z6223 u82 82) u116 116),Z459,Z459⟩,⟨(R u32 Z1413 32),(R (R Z7195 u82 82) u104 104),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z5063 u100 100)⟩,⟨⟨Z714,(R Z6554 u98 98),Z714,Z714⟩,⟨Z1819,(R (R Z7446 u98 98) u104 104),Z1819,Z1819⟩,(R u63 Z3267 63),Z5307⟩,⟨⟨Z949,(R (R (R Z6757 u68 68) u82 82) u104 104),Z949,Z949⟩,⟨Z2110,(R Z7660 u104 104),Z2110,Z2110⟩,Z3619,(R (R (R Z5543 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5583 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,(R (R (R Z6803 u68 68) u88 88) u116 116),Z984,Z984⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7727 u116 116),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3703⟩,⟨⟨(R u15 Z309 15),(R Z6102 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1191 32),(R Z7006 u116 116),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2477 u44 44),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u79 Z556 79),(R Z6350 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z7240 u82 82),Z1500,Z1500⟩,(R u108 Z3116 108),(R Z5156 u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z6618 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1926 38),(R (R Z7512 u88 88) u98 98),(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z3352,Z5350⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5954 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R (R (R Z6845 u68 68) u98 98) u116 116),Z1032,Z1032⟩,(R u108 (R Z2291 u76 76) 108),Z3799⟩,⟨⟨Z366,Z6154,Z366,Z366⟩,⟨(R Z1259 u26 26),(R (R Z7085 u88 88) u98 98),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2666,(R Z4867 u100 100)⟩,⟨⟨(R u79 Z645 79),(R Z6410 u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7308 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R Z3203 u54 54),Z5218⟩,⟨⟨(R u15 Z762 15),(R Z6671 u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),(R (R Z7539 u88 88) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3437,(R (R Z5419 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6000 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1081,(R (R Z6910 u82 82) u104 104),Z1081,Z1081⟩,(R u38 Z2357 38),Z3875⟩,⟨⟨(R u1 Z414 1),(R Z6200 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z7160 u116 116),Z1387,Z1387⟩,(R u63 Z2820 63),(R Z4950 u76 76)⟩,⟨⟨Z695,(R Z6507 u104 104),Z695,Z695⟩,⟨(R u38 Z1723 38),(R (R Z7408 u88 88) u116 116),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u127 Z3252 127),(R Z5248 u100 100)⟩,⟨⟨(R (R Z888 u26 26) u50 50),(R (R Z6728 u68 68) u116 116),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨(R u38 Z2044 38),(R Z7622 u122 122),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3531,(R (R Z5509 u26 26) u90 90)⟩⟩,⟨⟨⟨Z275,(R Z6046 u88 88),Z275,Z275⟩,⟨Z1130,(R (R Z6958 u88 88) u122 122),Z1130,Z1130⟩,Z2390,(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R Z484 u26 26),(R Z6238 u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z7204 u82 82) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,Z2977,(R (R Z5074 u26 26) u90 90)⟩,⟨⟨Z718,(R (R Z6560 u98 98) u116 116),Z718,Z718⟩,⟨Z1825,(R Z7470 u104 104),Z1825,Z1825⟩,(R u63 Z3272 63),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z6767 u68 68),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7689 u98 98),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3637,(R (R (R Z5549 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5761 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R (R Z6819 u68 68) u98 98),Z988,Z988⟩,⟨(R u108 Z2218 108),(R (R Z7738 u98 98) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3756⟩,⟨⟨(R u79 Z331 79),Z6126,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1195,(R (R Z7019 u104 104) u116 116),Z1195,Z1195⟩,(R Z2504 u104 104),Z4812⟩,⟨⟨Z586,(R (R Z6363 u88 88) u98 98),Z586,Z586⟩,⟨Z1510,(R (R Z7245 u82 82) u116 116),Z1510,Z1510⟩,(R u63 Z3126 63),Z5193⟩,⟨⟨(R u79 Z748 79),(R Z6627 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1933 38),(R Z7518 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3392,(R Z5375 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5963 u68 68) u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,(R (R (R Z6866 u68 68) u104 104) u116 116),Z1051,Z1051⟩,Z2295,Z3830⟩,⟨⟨Z376,(R Z6167 u122 122),Z376,Z376⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z7094 u88 88) u122 122),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R Z2671 u50 50),Z4902⟩,⟨⟨(R u79 Z656 79),Z6434,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7333 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u118 Z3218 118),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6699 u122 122),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z2032 38),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3456,(R (R Z5425 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6019 u68 68) u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1088,(R Z6932 u88 88),Z1088,Z1088⟩,Z2364,Z3881⟩,⟨⟨(R u65 Z437 65),(R (R Z6207 u82 82) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R Z7177 u82 82),Z1393,Z1393⟩,(R u127 Z2852 127),(R (R (R Z4972 u26 26) u76 76) u90 90)⟩,⟨⟨Z705,(R Z6531 u122 122),Z705,Z705⟩,⟨Z1786,(R Z7427 u104 104),Z1786,Z1786⟩,(R u127 Z3257 127),(R Z5273 u100 100)⟩,⟨⟨Z925,(R (R Z6747 u68 68) u122 122),Z925,Z925⟩,⟨Z2048,Z7635,Z2048,Z2048⟩,Z3589,(R (R Z5520 u26 26) u90 90)⟩⟩,⟨⟨⟨Z285,(R Z6062 u98 98),Z285,Z285⟩,⟨Z1168,Z6974,Z1168,Z1168⟩,(R Z2398 u102 102),Z4777⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6272,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1468 u31 31),(R (R Z7211 u82 82) u88 88),(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R (R Z2991 u26 26) u50 50),Z5101⟩,⟨⟨Z722,Z6578,Z722,Z722⟩,⟨Z1834,(R (R Z7491 u88 88) u98 98),Z1834,Z1834⟩,(R u127 Z3292 127),Z5323⟩,⟨⟨Z971,(R (R Z6779 u68 68) u88 88),Z971,Z971⟩,⟨Z2142,(R (R Z7696 u98 98) u122 122),Z2142,Z2142⟩,Z3651,(R (R Z5564 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5571 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z977,(R (R Z6793 u68 68) u88 88),Z977,Z977⟩,⟨Z2154,(R Z7711 u122 122),Z2154,Z2154⟩,Z3680⟩,⟨⟨(R Z297 u102 102),Z6079,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),(R Z6985 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z4784⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6306,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,(R Z7227 u82 82),Z1482,Z1482⟩,(R u127 Z3063 127),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨(R u15 Z732 15),(R Z6599 u122 122),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z7501 u88 88),Z1897,Z1897⟩,Z3317,(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5773 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z6832 u68 68) u104 104),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2241,(R Z7769 u104 104),Z2241,Z2241⟩,Z3762⟩,⟨⟨(R u79 Z343 79),Z6139,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1200 32),(R Z7047 u82 82),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u49 Z2598 49),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨Z618,(R Z6386 u88 88),Z618,Z618⟩,⟨(R Z1525 u26 26),(R (R (R Z7254 u82 82) u98 98) u116 116),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u127 Z3153 127),Z5204⟩,⟨⟨(R u79 Z754 79),(R (R Z6643 u104 104) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R (R Z7524 u88 88) u98 98) u104 104),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,Z3399,Z5393⟩⟩,⟨⟨⟨Z164,(R (R Z5976 u68 68) u88 88),Z164,Z164⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z6887 u88 88),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,Z2343,Z3849⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z6184 u82 82),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1355,(R Z7117 u122 122),Z1355,Z1355⟩,(R u118 (R u114 Z2792 114) 118),(R Z4924 u76 76)⟩,⟨⟨Z671,(R Z6454 u98 98),Z671,Z671⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z7398 u88 88),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u63 Z3238 63),(R (R Z5229 u26 26) u90 90)⟩,⟨⟨(R u79 Z793 79),(R Z6715 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2037,(R (R Z7563 u88 88) u122 122),Z2037,Z2037⟩,Z3493,Z5447⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6031,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1102 u54 54),(R Z6947 u88 88),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2375,(R Z4744 u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z6218 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z7191 u82 82),Z1404,Z1404⟩,(R Z2882 u54 54),(R (R Z5019 u76 76) u100 100)⟩,⟨⟨Z710,(R (R Z6543 u98 98) u104 104),Z710,Z710⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z7441 u116 116),(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩,Z3264,Z5289⟩,⟨⟨Z939,(R (R Z6753 u68 68) u82 82),Z939,Z939⟩,⟨Z2104,(R Z7646 u98 98),Z2104,Z2104⟩,Z3616,(R (R Z5528 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5580 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R (R Z6798 u68 68) u88 88),Z981,Z981⟩,⟨(R u108 Z2166 108),(R (R Z7717 u104 104) u122 122),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3694⟩,⟨⟨(R u15 Z302 15),(R Z6091 u116 116),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1185,(R Z6992 u98 98),Z1185,Z1185⟩,(R u127 (R u79 Z2446 79) 127),Z4792⟩,⟨⟨(R u79 Z550 79),(R Z6338 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z7235 u82 82) u116 116),Z1496,Z1496⟩,Z3086,(R Z5128 u100 100)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6607,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z7508 u88 88),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3325,(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5850,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z6841 u68 68) u98 98) u104 104),Z1023,Z1023⟩,⟨(R u108 Z2280 108),(R (R Z7829 u104 104) u122 122),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3773⟩,⟨⟨Z353,(R Z6144 u104 104),Z353,Z353⟩,⟨Z1247,(R Z7082 u88 88),Z1247,Z1247⟩,Z2657,(R Z4864 u100 100)⟩,⟨⟨(R u15 Z622 15),(R (R Z6399 u88 88) u122 122),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1546,(R (R (R Z7275 u82 82) u104 104) u116 116),Z1546,Z1546⟩,Z3190,(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R u15 Z759 15),Z6659,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R (R (R Z7530 u88 88) u98 98) u122 122),Z2001,Z2001⟩,Z3420,Z5412⟩⟩,⟨⟨⟨Z194,(R (R Z5992 u68 68) u98 98),Z194,Z194⟩,⟨Z1077,(R (R Z6903 u82 82) u88 88),Z1077,Z1077⟩,Z2348,Z3868⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z6195 u82 82) u98 98),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1375,(R (R Z7136 u98 98) u122 122),Z1375,Z1375⟩,Z2806,(R (R (R Z4938 u26 26) u76 76) u90 90)⟩,⟨⟨Z689,(R Z6482 u116 116),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7402 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3249 127),(R (R Z5233 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6721 u68 68) u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2041 38),(R Z7611 u122 122),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3517,Z5503⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z6036 u82 82),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u118 Z1122 118),(R (R Z6952 u88 88) u104 104),(R u118 Z1122 118),(R u118 Z1122 118)⟩,Z2384,Z4761⟩,⟨⟨Z472,(R (R Z6230 u82 82) u122 122),Z472,Z472⟩,⟨Z1429,(R (R Z7199 u82 82) u116 116),Z1429,Z1429⟩,(R u49 Z2920 49),Z5070⟩,⟨⟨Z715,(R Z6556 u98 98),Z715,Z715⟩,⟨Z1821,(R (R Z7450 u98 98) u116 116),Z1821,Z1821⟩,(R u63 (R u32 Z3268 32) 63),Z5310⟩,⟨⟨Z951,(R (R Z6760 u68 68) u82 82),Z951,Z951⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7670 u104 104) u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3620,(R (R (R Z5544 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5584 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z985,(R (R (R Z6805 u68 68) u88 88) u122 122),Z985,Z985⟩,⟨Z2189,(R Z7729 u122 122),Z2189,Z2189⟩,Z3721⟩,⟨⟨(R u15 Z314 15),Z6110,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1192,(R Z7008 u122 122),Z1192,Z1192⟩,Z2478,(R Z4803 u100 100)⟩,⟨⟨(R u79 Z557 79),(R Z6354 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1502 32),(R (R Z7241 u82 82) u104 104),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R (R Z3119 u116 116) u122 122),Z5187⟩,⟨⟨(R u79 Z745 79),(R Z6619 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1928 38),(R Z7513 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3357,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5956 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,(R (R (R Z6847 u68 68) u98 98) u122 122),Z1037,Z1037⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3823⟩,⟨⟨Z369,Z6155,Z369,Z369⟩,⟨(R Z1260 u26 26),(R (R Z7088 u88 88) u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2667,Z4879⟩,⟨⟨(R u79 Z646 79),Z6416,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u96 96),(R Z7309 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u118 Z3211 118),Z5219⟩,⟨⟨(R u15 Z763 15),(R Z6690 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),(R Z7542 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3451,(R (R (R Z5421 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6003 u68 68) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1082,(R (R Z6914 u82 82) u116 116),Z1082,Z1082⟩,(R u38 Z2359 38),Z3878⟩,⟨⟨(R u1 Z415 1),(R Z6202 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R (R Z7171 u116 116) u122 122),Z1389,Z1389⟩,(R u63 Z2826 63),(R (R (R Z4952 u26 26) u76 76) u90 90)⟩,⟨⟨Z697,Z6518,Z697,Z697⟩,⟨(R Z1736 u50 50),(R (R Z7410 u88 88) u122 122),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u127 Z3253 127),Z5255⟩,⟨⟨(R (R Z889 u26 26) u50 50),(R (R Z6731 u68 68) u82 82),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨(R u38 Z2045 38),(R Z7629 u122 122),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3536,(R (R (R Z5511 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z276,Z6050,Z276,Z276⟩,⟨(R Z1153 u31 31),(R Z6970 u122 122),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2393,Z4772⟩,⟨⟨(R Z485 u26 26),Z6244,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z7205 u82 82) u88 88) u98 98),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R (R Z2987 u26 26) u50 50),(R Z5078 u100 100)⟩,⟨⟨Z719,(R (R Z6566 u98 98) u122 122),Z719,Z719⟩,⟨Z1828,(R (R Z7473 u104 104) u122 122),Z1828,Z1828⟩,(R u63 (R u32 Z3273 32) 63),Z5315⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z6768 u68 68),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7690 u98 98) u104 104),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3639,(R (R (R Z5550 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5764 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R (R Z6822 u68 68) u104 104),Z989,Z989⟩,⟨(R u108 Z2219 108),(R (R Z7750 u98 98) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3758⟩,⟨⟨(R u79 Z334 79),(R Z6130 u98 98),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1196 32),(R (R Z7039 u82 82) u88 88),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u49 Z2514 49),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R Z587 u44 44),(R Z6370 u88 88),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1514 32),(R (R Z7247 u82 82) u122 122),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u63 Z3127 63),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u79 Z749 79),(R Z6631 u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1935 38),(R (R Z7519 u88 88) u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3393,(R Z5378 u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5964 u68 68) u82 82),Z158,Z158⟩,⟨Z1052,(R Z6870 u68 68),Z1052,Z1052⟩,Z2318,Z3832⟩,⟨⟨Z377,(R Z6172 u82 82),Z377,Z377⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z7101,(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,(R Z2673 u50 50),(R Z4917 u76 76)⟩,⟨⟨(R u79 Z657 79),(R Z6438 u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7336 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u118 Z3223 118),(R (R Z5223 u26 26) u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R Z6706 u116 116) u122 122),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2033 38),(R (R (R Z7551 u88 88) u104 104) u122 122),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3458,(R (R Z5427 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6026 u68 68) u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1090,Z6934,Z1090,Z1090⟩,(R u38 Z2365 38),(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R Z6208 u82 82) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z7181 u82 82) u104 104),Z1394,Z1394⟩,(R (R Z2855 u115 115) u117 117),(R (R (R Z4977 u26 26) u76 76) u90 90)⟩,⟨⟨Z706,(R Z6534 u98 98),Z706,Z706⟩,⟨Z1788,(R Z7434 u98 98),Z1788,Z1788⟩,(R u127 Z3259 127),(R Z5274 u100 100)⟩,⟨⟨Z926,(R (R Z6748 u68 68) u82 82),Z926,Z926⟩,⟨Z2049,(R Z7636 u104 104),Z2049,Z2049⟩,Z3602,(R (R (R Z5522 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z287,(R Z6064 u98 98),Z287,Z287⟩,⟨Z1171,(R Z6975 u104 104),Z1171,Z1171⟩,(R Z2399 u102 102),Z4780⟩,⟨⟨(R Z507 u76 76),(R Z6291 u122 122),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1470 u31 31),(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u63 Z3024 63),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z723,Z6580,Z723,Z723⟩,⟨Z1837,(R (R Z7494 u88 88) u104 104),Z1837,Z1837⟩,(R u127 Z3293 127),Z5324⟩,⟨⟨Z972,(R Z6782 u68 68),Z972,Z972⟩,⟨Z2144,(R Z7698 u104 104),Z2144,Z2144⟩,Z3661,(R (R Z5567 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18104 ok18104)
