import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s22896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 1080983764853276700) (lf 101716168335497) (lf 101716168335497)) (node (lf 68725987057693) (lf 122608835559494) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 891820483057057828) (lf 2056439) (lf 2056439))) (node (node (lf 92918464454789) (lf 1008923977362178134) (lf 92918464454789) (lf 92918464454789)) (node (lf 1107986675685277846) (lf 123157516910646) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15638241477) (lf 666607514057605128) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 114361557975088) (lf 3162411) (lf 3162411))) (node (node (lf 936836693155233932) (lf 7896134284241535614992) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1908873) (lf 1008926169741606996) (lf 1908873) (lf 1908873)) (node (lf 1957999) (lf 76969035464716) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 9003074065242245660740) (lf 3277149) (lf 3277149))) (node (node (lf 10478164980977407000588) (lf 1008919572671741976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102158438020455122562727954) (lf 936830092729516052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 7748434233061047418900) (lf 8121147507) (lf 8121147507)) (lf 1008913528579162128))) (node (node (node (lf 1204363) (lf 1116999922186387510) (lf 1204363) (lf 1204363)) (node (lf 1941645) (lf 113260972589096) (lf 1941645) (lf 1941645)) (node (lf 1827031) (lf 1062972120760156228) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 1098993765584617508) (lf 2105569) (lf 2105569))) (node (node (lf 11476885643) (lf 79170474541072) (lf 11476885643) (lf 11476885643)) (node (lf 2105529) (lf 13825065018) (lf 2105529) (lf 2105529)) (node (lf 16577781959) (lf 990866690986508296) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1062958370958917680) (lf 3506487) (lf 3506487))) (node (node (lf 14161240211) (lf 1008885489690476560) (lf 14161240211) (lf 14161240211)) (node (lf 1695823) (lf 1004384089891045384) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 1098955282677366796) (lf 62129722695729) (lf 62129722695729)) (lf 3309929)) (node (node (lf 1269911) (lf 92362869375004) (lf 1269911) (lf 1269911)) (node (lf 64327672045637) (lf 107758515421220) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 9002902902068126203924) (lf 70926621122665) (lf 70926621122665)) (lf 117660831105048))) (node (node (node (lf 4630814725) (lf 13826023502) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 1008898683830009896) (lf 62125695688745) (lf 62125695688745)) (node (lf 876647) (lf 1004418179181199434) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301))) (node (node (lf 5301723143) (lf 79173158928400) (lf 5301723143) (lf 5301723143)) (node (lf 11953940565910645915652) (lf 119860592590926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 990866690986606600) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 1099008059235991600) (lf 3211591) (lf 3211591))) (node (node (lf 1237015) (lf 92362869375000) (lf 1237015) (lf 1237015)) (node (lf 8781650092566125265038) (lf 1062924286098661384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 882786895388770324) (lf 1990771) (lf 1990771)) (lf 3539321)) (node (node (lf 303139) (lf 1116988373152940060) (lf 303139) (lf 303139)) (node (lf 16711950551) (lf 122607895887910) (lf 16711950551) (lf 16711950551)) (node (lf 141303956185273) (lf 909818389160312868) (lf 141303956185273) (lf 141303956185273)) (lf 1335324))) (node (node (node (lf 11208302727) (lf 1597564) (lf 11208302727) (lf 11208302727)) (node (lf 7852154901) (lf 11677630510) (lf 7852154901) (lf 7852154901)) (node (lf 1990851) (lf 1044950569250971730) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 1044928579018031146) (lf 3440925) (lf 3440925))) (node (node (lf 18143082815497) (lf 8855256889685120040976) (lf 18143082815497) (lf 18143082815497)) (node (lf 15637995717) (lf 123159932829786) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 8117504215927661133832) (lf 15906726059) (lf 15906726059)) (node (lf 3539279) (lf 1062963873617641552) (lf 3539279) (lf 3539279))) (node (node (lf 1261025489527668744) (lf 1080963973643681816) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132506252353743) (lf 1044912086343999500) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528306159701) (lf 9002776801278559600660) (lf 66528306159701) (lf 66528306159701)) (lf 10939293754)) (node (node (lf 6715398561535624495238) (lf 14362001436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138003407855819) (lf 111057050353712) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 114354578391076) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 11274616867)))) (node (node (node (node (lf 155659) (lf 1008913530592428078) (lf 155659) (lf 155659)) (node (lf 127554691580040) (lf 131949717749788) (lf 127554691580040) (lf 127554691580040)) (node (lf 15034196186) (lf 891820484734795844) (lf 15034196186) (lf 15034196186)) (node (lf 1958111) (lf 990899676335603748) (lf 1958111) (lf 1958111))) (node (node (lf 756683911430455428) (lf 1008926176385433690) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16711622839) (lf 8265069186607118663734) (lf 16711622839) (lf 16711622839)) (node (lf 1099008067021611204) (lf 828743704423596040) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178801) (lf 134152767569968) (lf 3178801) (lf 3178801))) (node (node (lf 1812111379) (lf 963849490866536464) (lf 1812111379) (lf 1812111379)) (node (lf 12175328519692063694914) (lf 8855446081551400173658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960527) (lf 1044912086343516172) (lf 7449960527) (lf 7449960527)) (node (lf 3440993) (lf 9003002014245277368400) (lf 3440993) (lf 3440993))) (node (node (lf 270351) (lf 131948912214040) (lf 270351) (lf 270351)) (node (lf 133605361344659) (lf 990873288258060308) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 882806691967041556) (lf 16712130803) (lf 16712130803)) (lf 13086457880))) (node (node (node (lf 1597587) (lf 1597498) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 131952670539816) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555735073) (lf 1004413780866187334) (lf 53332555735073) (lf 53332555735073)) (node (lf 3219847) (lf 1099005860212703268) (lf 3219847) (lf 3219847))) (node (node (lf 15944059559947) (lf 79173158895632) (lf 15944059559947) (lf 15944059559947)) (node (lf 581699) (lf 16643981370) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 6567788562548890320904) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 1044946171204288560) (lf 3440955) (lf 3440955))) (node (node (lf 1946329107) (lf 92361661317144) (lf 1946329107) (lf 1946329107)) (node (lf 61028197556295) (lf 101164197339144) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991730552880) (lf 936849886958714892) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244397)) (node (node (lf 999887088542466190) (lf 1008898681950502940) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1761367) (lf 111057050353700) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623464) (lf 9002947938064399990804) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 131952334995480))) (node (node (node (lf 10000375941) (lf 14362001443) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795094032) (lf 819750793585803310) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1892581) (lf 1062960569982378058) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 7748515307749944885286) (lf 3408145) (lf 3408145))) (node (node (lf 11745239183) (lf 8264898028930557345808) (lf 11745239183) (lf 11745239183)) (node (lf 47834057990151) (lf 13825441870) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803241) (lf 7231925392399170682888) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342663) (lf 9002947954557074407474) (lf 3342663) (lf 3342663))) (node (node (lf 5838921751) (lf 1080956277062172696) (lf 5838921751) (lf 5838921751)) (node (lf 53331750412305) (lf 666609717040283660) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 945837291111481364) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 1368227) (lf 100061195714588) (lf 1368227) (lf 1368227)) (node (lf 51133398278219) (lf 1004418176765280294) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1098969576328445988) (lf 2056315) (lf 2056315)) (lf 13086916636))) (node (node (node (lf 11208417415) (lf 1008919579315667022) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 11677958190) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 1062970465587028060) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 882806693443436586) (lf 3440927) (lf 3440927))) (node (node (lf 44533509398537) (lf 79170474819600) (lf 44533509398537) (lf 44533509398537)) (node (lf 1908935) (lf 136354475212896) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 8560280116893024223240) (lf 16846250155) (lf 16846250155)) (node (lf 3293521) (lf 1099008063799459948) (lf 3293521) (lf 3293521))) (node (node (lf 6107144219) (lf 123151745237016) (lf 6107144219) (lf 6107144219)) (node (lf 15101206673) (lf 1004393986301149204) (lf 15101206673) (lf 15101206673)) (node (lf 66528306045013) (lf 891794094777827348) (lf 66528306045013) (lf 66528306045013)) (lf 89619861569552)) (node (node (lf 8486322024707295297670) (lf 16643981340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224371956933029675162) (lf 120952655151152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498824900700) (lf 134148203610148) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 927848736896958504)))) (node (node (node (node (lf 1138821) (lf 13087719478) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 783718702461075496) (lf 58827831894059) (lf 58827831894059)) (node (lf 1835229) (lf 936856481008582724) (lf 1835229) (lf 1835229)) (node (lf 8658067553) (lf 990900775847247908) (lf 8658067553) (lf 8658067553))) (node (node (lf 5033385995) (lf 123156242071648) (lf 5033385995) (lf 5033385995)) (node (lf 67623924883483) (lf 8855401025763917086774) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047274567) (lf 8559955857719852957704) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 945863679390810160) (lf 3375413) (lf 3375413))) (node (node (lf 5570453523) (lf 79173159387152) (lf 5570453523) (lf 5570453523)) (node (lf 99740291233317385788735498) (lf 1117024657305698416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 9002758782482003574796) (lf 16175194319) (lf 16175194319)) (node (lf 3539297) (lf 9003056058540317540434) (lf 3539297) (lf 3539297))) (node (node (lf 188431) (lf 119855089664024) (lf 188431) (lf 188431)) (node (lf 1089990970752647314) (lf 1062930883168428052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 1098979474081218580) (lf 16577880279) (lf 16577880279)) (lf 107214597963800))) (node (node (node (lf 1409359877) (lf 123156241842234) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 8265069178910537269288) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095471648) (lf 990900776048754758) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 882796790993518630) (lf 3318163) (lf 3318163))) (node (node (lf 1206980094170578948) (lf 79168729743376) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1630403) (lf 131948912214074) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 8117315064743311228936) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3547567) (lf 1044949469739221040) (lf 3547567) (lf 3547567))) (node (node (lf 5704458261) (lf 113254932381720) (lf 5704458261) (lf 5704458261)) (node (lf 100949364644899552838074382) (lf 909801897895477256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856721) (lf 9002893890470824935436) (lf 132507057856721) (lf 132507057856721)) (lf 3482023)) (node (node (lf 6509830173) (lf 819750793317302300) (lf 6509830173) (lf 6509830173)) (node (lf 12618104422856248672278) (lf 122609640030244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 8560280123490093989908) (lf 16712130793) (lf 16712130793)) (lf 8322048024))) (node (node (node (lf 1543577607) (lf 14631329882) (lf 1543577607) (lf 1543577607)) (node (lf 133602945163411) (lf 8264961095818015064110) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876131) (lf 1004418179583852624) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8560199068592405823526) (lf 3375385) (lf 3375385))) (node (node (lf 11745222791) (lf 95667175669776) (lf 11745222791) (lf 11745222791)) (node (lf 12027736550504384708614) (lf 16107044948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 882806691161735176) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 891820490707484740) (lf 3260747) (lf 3260747))) (node (node (lf 14429642887) (lf 11677319192) (lf 14429642887) (lf 14429642887)) (node (lf 1513262256791076880) (lf 76972189679628) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880275) (lf 1098959680723779604) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 1368103) (lf 100063880069148) (lf 1368103) (lf 1368103)) (node (lf 51133398212635) (lf 882798991828877354) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 909820588183601188) (lf 8255266907) (lf 8255266907)) (lf 123158389325852))) (node (node (node (lf 13745036271623) (lf 117660831105108) (lf 13745036271623) (lf 13745036271623)) (node (lf 101717107957927) (lf 8855446057362144362542) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 1099005860212703327) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 882803388063301680) (lf 3195173) (lf 3195173))) (node (node (lf 82209907429036952849072136) (lf 79173159174160) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 15638077637) (lf 16644014200) (lf 15638077637) (lf 15638077637)) (node (lf 13429788193594314408036) (lf 666609713080860684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 8117504248913009967172) (lf 3277139) (lf 3277139))) (node (node (lf 14698111115) (lf 13825064984) (lf 14698111115) (lf 14698111115)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 990873288056373268) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878301992559493136)) (node (node (lf 57727112241189) (lf 113258019799068) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332555817045) (lf 134148203995184) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 936846584397053988) (lf 1007711) (lf 1007711)) (lf 963877533915988008)))) (node (node (node (node (lf 1138823) (lf 1008906383028650038) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 11274764328) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 778327) (lf 990899676537126980) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 990906273405468708) (lf 17249018097) (lf 17249018097))) (node (node (lf 11476770955) (lf 756683904919994384) (lf 11476770955) (lf 11476770955)) (node (lf 516155) (lf 1008906380411404342) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 801715503818375176) (lf 16577798375) (lf 16577798375)) (node (lf 3522869) (lf 1098986069003108400) (lf 3522869) (lf 3522869))) (node (node (lf 14161191059) (lf 8265123208911926280208) (lf 14161191059) (lf 14161191059)) (node (lf 981897982089117834) (lf 122609640030271) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 882782497342357516) (lf 16040714415) (lf 16040714415)) (lf 3309923)) (node (node (lf 1319067) (lf 1117024657037197336) (lf 1319067) (lf 1319067)) (node (lf 51132995624981) (lf 122606686879780) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 7748515297854340235284) (lf 16577650871) (lf 16577650871)) (lf 1597464))) (node (node (node (lf 2483134469) (lf 136352529055802) (lf 2483134469) (lf 2483134469)) (node (lf 130853629149326) (lf 1116985074618368040) (lf 130853629149326) (lf 130853629149326)) (node (lf 9445746397716005126304) (lf 1098987168514957382) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293449) (lf 1044926379994775590) (lf 3293449) (lf 3293449))) (node (node (lf 1171471) (lf 981863889643995152) (lf 1171471) (lf 1171471)) (node (lf 1459221260487139394) (lf 131949717749818) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136905372803303) (lf 801715503818473480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 1044956066809086000) (lf 3260741) (lf 3260741))) (node (node (lf 1220754) (lf 131948911755288) (lf 1220754) (lf 1220754)) (node (lf 131405532684431) (lf 1004418174752014344) (lf 131405532684431) (lf 131405532684431)) (node (lf 1085498367919587536) (lf 9003001976861882023948) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375481)) (node (node (lf 1319057) (lf 963865983540641820) (lf 1319057) (lf 1319057)) (node (lf 14430134423) (lf 127558314950692) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 91262686642212) (lf 16712114409) (lf 16712114409)) (lf 100066497314844))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (node (lf 133052920774802) (lf 11677417518) (lf 133052920774802) (lf 133052920774802)) (node (lf 1892515) (lf 1062963868517261392) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 8707854085975643488294) (lf 3490073) (lf 3490073))) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1044936277747367944) (lf 7181262891) (lf 7181262891)) (node (lf 3408207) (lf 1098986073566904388) (lf 3408207) (lf 3408207))) (node (node (lf 10330320810210796666888) (lf 1116988373152940056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1513271053890756624) (lf 909804096918732812) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16309182643) (lf 7748380189865518874644) (lf 16309182643) (lf 16309182643)) (lf 3441023)) (node (node (lf 88859811120682653817520134) (lf 136347495383068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139091) (lf 1062942977796333610) (lf 138003542139091) (lf 138003542139091)) (node (lf 138004951548122) (lf 12348424228) (lf 138004951548122) (lf 138004951548122)) (lf 10939760668))) (node (node (node (lf 9740061028098481635332) (lf 136352529055828) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 135802102669479) (lf 1116988373421981742) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 828739306377019400) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 1098976173398310960) (lf 3162407) (lf 3162407))) (node (node (lf 114908697043081) (lf 131951059927056) (lf 114908697043081) (lf 114908697043081)) (node (lf 15637979273) (lf 9150593980134220103758) (lf 15637979273) (lf 15637979273)) (node (lf 1639378441600868452) (lf 7453151215494289850380) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490135) (lf 9002956971651933814852) (lf 3490135) (lf 3490135))) (node (node (lf 51129237020685) (lf 15033171992) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618214931) (lf 891794096455729172) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 828760197903564820) (lf 136355885498596) (lf 136355885498596)) (lf 927831143100301328)) (node (node (lf 26940786647049) (lf 136347495596060) (lf 26940786647049) (lf 26940786647049)) (node (lf 51133398294557) (lf 936846585403932722) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 114361557975076) (lf 2105595) (lf 2105595)) (lf 92369916493864))))) (node (node (node (node (node (lf 90117) (lf 927848737299611694) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 119855089664028) (lf 128105521160359) (lf 128105521160359)) (node (lf 68725718556701) (lf 122610311954524) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 909834881834975268) (lf 2056431) (lf 2056431))) (node (node (lf 9731907717) (lf 1080981571400237142) (lf 9731907717) (lf 9731907717)) (node (lf 1107986675685179542) (lf 131953610063926) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16443613413) (lf 6124985639985762959368) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 120958627840048) (lf 3309867) (lf 3309867))) (node (node (lf 936836693155233928) (lf 8043708236831480463376) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1044949476048404616) (lf 1117015860944044116) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7584211047) (lf 801717702841630732) (lf 7584211047) (lf 7584211047)) (node (lf 3318163) (lf 9002947965552190685254) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875768844) (lf 113258019799064) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 102158438020456222074355730) (lf 1004417076045676564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 8560090972305744085012) (lf 8121147479) (lf 8121147479)) (lf 1080953530431176720))) (node (node (node (lf 1335435) (lf 100066497888310) (lf 1335435) (lf 1335435)) (node (lf 15839084684) (lf 11274977320) (lf 15839084684) (lf 15839084684)) (node (lf 1827023) (lf 1098986069003329604) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1044956066809085988) (lf 3162371) (lf 3162371))) (node (node (lf 13624369291) (lf 1008885487810838544) (lf 13624369291) (lf 13624369291)) (node (lf 17181376672) (lf 688186) (lf 17181376672) (lf 17181376672)) (node (lf 16577781927) (lf 1044909887320260616) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 1098987168514752560) (lf 3522871) (lf 3522871))) (node (node (lf 14161436819) (lf 9150666003643397701648) (lf 14161436819) (lf 14161436819)) (node (lf 44535523139655) (lf 74773166325768) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722499121) (lf 8117369110137863028748) (lf 62129722499121) (lf 62129722499121)) (lf 3342697)) (node (node (lf 1269903) (lf 11274616860) (lf 1269903) (lf 1269903)) (node (lf 51132995510293) (lf 122608700391460) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 9002920916466635718676) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 119859854393368))) (node (node (node (lf 9463472261) (lf 688163) (lf 9463472261) (lf 9463472261)) (node (lf 62125695688721) (lf 9150666016837537234984) (lf 62125695688721) (lf 62125695688721)) (node (lf 942187) (lf 990902975072010314) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453))) (node (node (lf 5301985295) (lf 756683906128085008) (lf 5301985295) (lf 5301985295)) (node (lf 125357547602052) (lf 123159127523406) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789388457) (lf 1044909887320358920) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227975) (lf 9002893911361545863218) (lf 3227975) (lf 3227975))) (node (node (lf 3691192343) (lf 11274616856) (lf 3691192343) (lf 3691192343)) (node (lf 8781650092016033906830) (lf 1062972116733624328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 891794094777729044) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 319523) (lf 95665833492508) (lf 319523) (lf 319523)) (node (lf 2040023) (lf 882796792805621798) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 936839987327189028) (lf 17249018041) (lf 17249018041)) (lf 1597468))) (node (node (node (lf 13355786375) (lf 113262784577614) (lf 13355786375) (lf 13355786375)) (node (lf 7852040213) (lf 123156980039726) (lf 7852040213) (lf 7852040213)) (node (lf 1990819) (lf 1062964968028889170) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1098971775351783466) (lf 3490077) (lf 3490077))) (node (node (lf 26939175837705) (lf 9150404794865009737744) (lf 26939175837705) (lf 26939175837705)) (node (lf 13356277897) (lf 131956025983066) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819)) (node (lf 3178833) (lf 1098992670636671056) (lf 3178833) (lf 3178833))) (node (node (lf 1269787) (lf 1116992771199516696) (lf 1269787) (lf 1269787)) (node (lf 123709085573265) (lf 1062926485121916940) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121131123) (lf 801722100888240148) (lf 8121131123) (lf 8121131123)) (lf 123156241842243)) (node (node (lf 8486322024707362447522) (lf 14630469660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410684874907) (lf 114355585286192) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619436) (lf 120952453464100) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 11275624488)))) (node (node (node (node (lf 286739) (lf 1080971124630487086) (lf 286739) (lf 286739)) (node (lf 1044936279962468488) (lf 136347764326428) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15034196186) (lf 1004411581708681284) (lf 15034196186) (lf 15034196186)) (node (lf 1153058960071049438) (lf 1044942872669356068) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1138699) (lf 1080987066810892384) (lf 1138699) (lf 1138699)) (node (lf 136901614297257) (lf 9150512902146787754038) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 891820483057057840) (lf 3211569) (lf 3211569))) (node (node (lf 5570207763) (lf 981863889644453904) (lf 5570207763) (lf 5570207763)) (node (lf 12175256455500754599946) (lf 9150593986731289870426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 1098955282677268492) (lf 7449731119) (lf 7449731119)) (node (lf 3473761) (lf 9003056057440805912656) (lf 3473761) (lf 3473761))) (node (node (lf 778273) (lf 136347495596056) (lf 778273) (lf 778273)) (node (lf 1089990970954113218) (lf 1004423673115541524) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 936849887495585812) (lf 16712130791) (lf 16712130791)) (lf 92369915805720))) (node (node (node (lf 7158066364012550996100) (lf 113260637044794) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 136350717116456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12987084341976450695248) (lf 936857580520210502) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227907) (lf 1099008059235991588) (lf 3227907) (lf 3227907))) (node (node (lf 15944059559941) (lf 756683904920027152) (lf 15944059559941) (lf 15944059559941)) (node (lf 614467) (lf 1015866) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 828753600028393480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 1098989367538040880) (lf 3506491) (lf 3506491))) (node (node (lf 1946361877) (lf 95660598853656) (lf 1946361877) (lf 1946361877)) (node (lf 43435743043599) (lf 882780300131205128) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 1044936278015803404) (lf 132507192107241) (lf 132507192107241)) (lf 3309933)) (node (node (lf 1318945) (lf 1080956277062172700) (lf 1318945) (lf 1318945)) (node (lf 65426781003847) (lf 122609103093796) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693423836756607080) (lf 8117513229723985657876) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 131954482479128))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (node (lf 1369155862660448272) (lf 100067235512366) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1925349) (lf 1062972121162809418) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 8560172046994641551398) (lf 3440913) (lf 3440913))) (node (node (lf 13892722831) (lf 8855193839290336739344) (lf 13892722831) (lf 13892722831)) (node (lf 12027736550504854511682) (lf 14362001492) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145129) (lf 7674647250169005228040) (lf 16175145129) (lf 16175145129)) (node (lf 3162443) (lf 9002956961756329164850) (lf 3162443) (lf 3162443))) (node (node (lf 12282159251) (lf 92367298560024) (lf 12282159251) (lf 12282159251)) (node (lf 62127843434513) (lf 1004384090159480844) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 990873288056274964) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 1400995) (lf 1008906378532012060) (lf 1400995) (lf 1400995)) (node (lf 67626206978131) (lf 1004423674323501094) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615731) (lf 93461709930532) (lf 8389615731) (lf 8389615731)) (lf 117658683621404))) (node (node (node (lf 13356032135) (lf 1080977171206242382) (lf 13356032135) (lf 13356032135)) (node (lf 11437260579116744491030) (lf 8265069182209072152622) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7852597349) (lf 1062972122370768988) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1044936280029069354) (lf 3490079) (lf 3490079))) (node (node (lf 82208726765350394861289480) (lf 1008885487811117072) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1630345) (lf 15033401440) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 8707854069482969071624) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 9002902928456405270596) (lf 3162451) (lf 3162451))) (node (node (lf 6107389979) (lf 131948912001048) (lf 6107389979) (lf 6107389979)) (node (lf 16174948497) (lf 1004396185324437524) (lf 16174948497) (lf 16174948497)) (node (lf 8121131109) (lf 909808493555744788) (lf 8121131109) (lf 8121131109)) (lf 756694357259911184)) (node (node (lf 1384489) (lf 1015836) (lf 1384489) (lf 1384489)) (node (lf 9224371956933029609626) (lf 122610311200816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 882803388063301668) (lf 1056887) (lf 1056887)) (lf 92369916166184)))) (node (node (node (node (lf 1204357) (lf 927848737836482614) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 100066832859176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1826911) (lf 1004417079266902084) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1098987168514752548) (lf 8658034801) (lf 8658034801))) (node (node (lf 5033517067) (lf 123158389555296) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957909034) (lf 9150548930943806783542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 990899676335603760) (lf 3391797) (lf 3391797))) (node (node (lf 10134659219) (lf 8265105194513416765456) (lf 10134659219) (lf 10134659219)) (node (lf 129207314800843) (lf 122605479125012) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 828755799320117260) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 778263) (lf 1080987063388209176) (lf 778263) (lf 778263)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 7305793440084505690132) (lf 16577880247) (lf 16577880247)) (lf 10939219992))) (node (node (node (lf 2483101701) (lf 123158389325882) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 8855364989270316662824) (lf 131403384938639) (lf 131403384938639)) (node (lf 12987084341976450596896) (lf 1004423676470984774) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 909818389160394790) (lf 3350935) (lf 3350935))) (node (node (lf 9731940491) (lf 9663905808) (lf 9731940491) (lf 9731940491)) (node (lf 1663171) (lf 1008923970718318650) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 8560036922513145774088) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178821) (lf 1062963868517138480) (lf 3178821) (lf 3178821))) (node (node (lf 5704491029) (lf 117653515763736) (lf 5704491029) (lf 5704491029)) (node (lf 114912858300559) (lf 1004413776705437704) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 8117504218126684389388) (lf 141303419347153) (lf 141303419347153)) (lf 3506545)) (node (node (lf 2214797329) (lf 11677319196) (lf 2214797329) (lf 2214797329)) (node (lf 12618104422856248573974) (lf 120952655151140) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 9003001981259928535060) (lf 136905775456441) (lf 136905775456441)) (lf 13087244312))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 100067571941522) (lf 8855256906177794457646) (lf 100067571941522) (lf 100067571941522)) (node (lf 1925351) (lf 990906273606893648) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 8117504232420335550502) (lf 3408153) (lf 3408153))) (node (node (lf 13892706439) (lf 8264925050528321617936) (lf 13892706439) (lf 13892706439)) (node (lf 98531217821735768159698950) (lf 16643981396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 891813890416492552) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 936856486981271620) (lf 3293515) (lf 3293515))) (node (node (lf 14429905047) (lf 927837185984806936) (lf 14429905047) (lf 14429905047)) (node (lf 1513271052884099088) (lf 882782499154460684) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880243) (lf 747678905225494548) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 30239724216359) (lf 475164) (lf 30239724216359) (lf 30239724216359)) (node (lf 67626072694859) (lf 1004410480452206634) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 945849385739436068) (lf 8255135803) (lf 8255135803)) (lf 131954482479132))) (node (node (node (lf 22541666230281) (lf 119859854393428) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957911) (lf 9150593962542034059310) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693637) (lf 1099005867393450088) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 936846584397054000) (lf 3227941) (lf 3227941))) (node (node (lf 79724190736521) (lf 113259361976336) (lf 79724190736521) (lf 79724190736521)) (node (lf 14027366537) (lf 1008919572671791182) (lf 14027366537) (lf 14027366537)) (node (lf 1639371844329750628) (lf 666609713886167052) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342675) (lf 8707800059272789360708) (lf 3342675) (lf 3342675))) (node (node (lf 119857170497674) (lf 688152) (lf 119857170497674) (lf 119857170497674)) (node (lf 50033618231379) (lf 101165002645524) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498596) (lf 1044916484390125588) (lf 136355885498596) (lf 136355885498596)) (lf 89619861815312)) (node (node (lf 26940786663433) (lf 117653516222492) (lf 26940786663433) (lf 26940786663433)) (node (lf 68725987057755) (lf 101167015911474) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 1044932977064558628) (lf 974959) (lf 974959)) (lf 981877088682983464)))) (node (node (node (node (lf 1204359) (lf 1008913531129298998) (lf 1204359) (lf 1204359)) (node (lf 1400973) (lf 92364614352936) (lf 1400973) (lf 1400973)) (node (lf 778319) (lf 1004423676336767044) (lf 778319) (lf 778319)) (node (lf 2105593) (lf 1044949469739221028) (lf 2105593) (lf 2105593))) (node (node (lf 13624254603) (lf 819734300642705424) (lf 13624254603) (lf 13624254603)) (node (lf 516151) (lf 9150666024534118629430) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 101164196855816) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 936857579513495600) (lf 3359031) (lf 3359031))) (node (node (lf 12013723795) (lf 981863891926204432) (lf 12013723795) (lf 12013723795)) (node (lf 1053955576127045770) (lf 122610311200831) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 936825693676109836) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691)) (node (node (lf 1319063) (lf 131949717749784) (lf 1319063) (lf 1319063)) (node (lf 64327135158341) (lf 4228251684) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 8117450179329202356244) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 113262784528408))) (node (node (node (lf 4630618117) (lf 10939760698) (lf 4630618117) (lf 4630618117)) (node (lf 130853629116558) (lf 92367298920488) (lf 130853629116558) (lf 130853629116558)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1062940778772693030) (lf 3326217) (lf 3326217))) (node (node (lf 3154255887) (lf 1008885487810871312) (lf 3154255887) (lf 3154255887)) (node (lf 1459212463387459588) (lf 136347764326458) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175145191) (lf 101164196954120) (lf 16175145191) (lf 16175145191)) (node (lf 3293509) (lf 1098999263142838320) (lf 3293509) (lf 3293509))) (node (node (lf 10000416900) (lf 136347495137304) (lf 10000416900) (lf 10000416900)) (node (lf 8781650092566125297862) (lf 990866691188293640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731837136) (lf 747678904554389524) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424633)) (node (node (lf 15100813457) (lf 981880382318559260) (lf 15100813457) (lf 15100813457)) (node (lf 135804116164807) (lf 129749620613156) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 801731996492808228) (lf 136905641238713) (lf 136905641238713)) (lf 107214597963804))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 1008901980485533742) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990891) (lf 1099000918584492112) (lf 1990891) (lf 1990891)) (node (lf 3244315) (lf 101166478655530) (lf 3244315) (lf 3244315))) (node (node (lf 9346855575561) (lf 819734302656217104) (lf 9346855575561) (lf 9346855575561)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1098979473275912200) (lf 16040960235) (lf 16040960235)) (node (lf 3440975) (lf 1044943977549987910) (lf 3440975) (lf 3440975))) (node (node (lf 1261025489527685140) (lf 95665833492504) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15101206735) (lf 936825694683004940) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 9002758786880050085908) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 100617059377319) (lf 8321974300) (lf 100617059377319) (lf 100617059377319)) (node (lf 138003542139083) (lf 12348809264) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084829) (lf 107756703318052) (lf 68727732084829) (lf 68727732084829)) (lf 13087244316))) (node (node (node (lf 92918464454791) (lf 13087244372) (lf 92918464454791) (lf 92918464454791)) (node (lf 135801968418983) (lf 12214288438) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 107764488110128) (lf 3227943) (lf 3227943))) (node (node (lf 114909770817677) (lf 136349106503696) (lf 114909770817677) (lf 114909770817677)) (node (lf 1908945) (lf 9150666037728258162766) (lf 1908945) (lf 1908945)) (node (lf 16175177963) (lf 7748299120674179547148) (lf 16175177963) (lf 16175177963)) (node (lf 3539291) (lf 8707854102468317904964) (lf 3539291) (lf 3539291))) (node (node (lf 10477894764999764770828) (lf 16107044888) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102158438020456222141603906) (lf 1004411578487455764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443654372) (lf 7231925398996240449556) (lf 16443654372) (lf 16443654372)) (lf 107212048072720)) (node (node (lf 57727649128485) (lf 981902372551442460) (lf 57727649128485) (lf 57727649128485)) (node (lf 68725718605853) (lf 1004423675128807474) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 127555697704996) (lf 2105591) (lf 2105591)) (lf 107213659013160))))) (node (node (node (node (node (lf 155653) (lf 107214061338670) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 1080987063388209180) (lf 128105521160329) (lf 128105521160329)) (node (lf 12839492374438441861204) (lf 127555697705055) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056415) (lf 936856480001851428) (lf 2056415) (lf 2056415))) (node (node (lf 11342520453) (lf 1117010368419266646) (lf 11342520453) (lf 11342520453)) (node (lf 1107986125593821334) (lf 136351656640566) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906676933) (lf 666607514862911496) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 127555697705008) (lf 3326251) (lf 3326251))) (node (node (lf 936836693155217544) (lf 8265069165716397735952) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1663051) (lf 131949717749844) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 882782497342259212) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 8560280150977884684358) (lf 3375457) (lf 3375457))) (node (node (lf 270363) (lf 119852807913496) (lf 270363) (lf 270363)) (node (lf 133605361377491) (lf 945837291984273428) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 8707664924895688933396) (lf 8121147447) (lf 8121147447)) (lf 89619862355984))) (node (node (node (lf 1597579) (lf 107214598537270) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 1843297) (lf 1099000917779185732) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1062970465587003428) (lf 3187075) (lf 3187075))) (node (node (lf 13624500363) (lf 1080943082922508304) (lf 13624500363) (lf 13624500363)) (node (lf 1597507) (lf 15033172026) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1098953083654012936) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 936859778536783920) (lf 3359035) (lf 3359035))) (node (node (lf 7748434236364146507923) (lf 1080943083728535568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61028331806791) (lf 1004396184519131144) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129454063665) (lf 9002812825677532119052) (lf 62129454063665) (lf 62129454063665)) (lf 3178861)) (node (node (lf 1237135) (lf 92364614205468) (lf 1237135) (lf 1237135)) (node (lf 64327672045589) (lf 108858027065380) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 7748569341049868779540) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 123156241842200))) (node (node (node (lf 10000343173) (lf 1335380) (lf 10000343173) (lf 10000343173)) (node (lf 62125695639569) (lf 1080956277868068904) (lf 62125695639569) (lf 62125695639569)) (node (lf 876579) (lf 1004423676739420234) (lf 876579) (lf 876579)) (node (lf 3326221) (lf 936849888703545382) (lf 3326221) (lf 3326221))) (node (node (lf 9731956875) (lf 92368640737296) (lf 9731956875) (lf 9731956875)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1062924286098276360) (lf 15638241449) (lf 15638241449)) (node (lf 3260743) (lf 9002902918560800620594) (lf 3260743) (lf 3260743))) (node (node (lf 5838675991) (lf 927833887449874456) (lf 5838675991) (lf 5838675991)) (node (lf 1712209) (lf 1098953083654496264) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 909808493555646484) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 352291) (lf 12214255644) (lf 352291) (lf 352291)) (node (lf 2040033) (lf 1004410480183771174) (lf 2040033) (lf 2040033)) (node (lf 16712016057) (lf 990883183660941348) (lf 16712016057) (lf 16712016057)) (lf 113260637044764))) (node (node (node (lf 11208351879) (lf 963883583041880142) (lf 11208351879) (lf 11208351879)) (node (lf 169328146415636) (lf 131953073193006) (lf 169328146415636) (lf 169328146415636)) (node (lf 8929278100447367282850) (lf 1099000918718709842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7674647268860702900266) (lf 3522845) (lf 3522845))) (node (node (lf 44531361882121) (lf 819734305340571664) (lf 44531361882121) (lf 44531361882121)) (node (lf 1712327) (lf 14630748250) (lf 1712327) (lf 1712327)) (node (lf 16040943787) (lf 9002947931467330224136) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 1098993770148298834) (lf 3211601) (lf 3211601))) (node (node (lf 1946378259) (lf 100063880069144) (lf 1946378259) (lf 1946378259)) (node (lf 132505178595473) (lf 81370236092436) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867093) (lf 101165002260500) (lf 68727597867093) (lf 68727597867093)) (lf 89619861536784)) (node (node (lf 8486285992611741450374) (lf 15033171996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9224371956933029675210) (lf 115455096930352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 127550328537124) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 11274838056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597996598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698237576) (lf 783718698031890472) (lf 127555698237576) (lf 127555698237576)) (node (lf 15034196186) (lf 909834883244310596) (lf 15034196186) (lf 15034196186)) (node (lf 8658067577) (lf 1062957271447273508) (lf 8658067577) (lf 8658067577))) (node (node (lf 2885787659) (lf 1080987068958376032) (lf 2885787659) (lf 2885787659)) (node (lf 16711622825) (lf 1008906378532257846) (lf 16711622825) (lf 16711622825)) (node (lf 7449944167) (lf 7748299118475156291592) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 909834881834975280) (lf 3244337) (lf 3244337))) (node (node (lf 5570224147) (lf 1008885487811330064) (lf 5570224147) (lf 5570224147)) (node (lf 12175328513094792527882) (lf 9150666047623862812768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 828753600296828940) (lf 16175194347) (lf 16175194347)) (node (lf 3490145) (lf 9003074071839315427408) (lf 3490145) (lf 3490145))) (node (node (lf 221207) (lf 8322187288) (lf 221207) (lf 221207)) (node (lf 981902380672499858) (lf 1044916484390510612) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 945857086750343188) (lf 16712130775) (lf 16712130775)) (lf 107213658325016))) (node (node (node (lf 1089541) (lf 13086916666) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 11275305000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12986944728738600452128) (lf 945864779774967878) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 801731996492890150) (lf 3285391) (lf 3285391))) (node (node (lf 9887580933094851559428) (lf 783705503086903312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 680003) (lf 1008919572671742010) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 7231871349203642138632) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 945870276460675120) (lf 3522875) (lf 3522875))) (node (node (lf 46731190542357) (lf 100059182235672) (lf 46731190542357) (lf 46731190542357)) (node (lf 100949364644900102929465358) (lf 1004410478170505224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 1098979473544347660) (lf 132507192107217) (lf 132507192107217)) (lf 3285391)) (node (node (lf 2214830105) (lf 1116985074618007580) (lf 2214830105) (lf 2214830105)) (node (lf 47834326425623) (lf 114355585286180) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 8560235087493820203028) (lf 136905775554793) (lf 136905775554793)) (lf 136352529055768))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 819750795330633774) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297))) (node (node (lf 11745222795) (lf 9150341744470226436112) (lf 11745222795) (lf 11745222795)) (node (lf 12027664488512300269574) (lf 14630469716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016041) (lf 8560090965708674318344) (lf 16712016041) (lf 16712016041)) (node (lf 3195211) (lf 9003056040948131495986) (lf 3195211) (lf 3195211))) (node (node (lf 14429642899) (lf 819750793317302296) (lf 14429642899) (lf 14429642899)) (node (lf 62128917192721) (lf 76972189581324) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 1044916484390027284) (lf 16443662547) (lf 16443662547)) (lf 3441021)) (node (node (lf 1466531) (lf 1080963973643681820) (lf 1466531) (lf 1466531)) (node (lf 51133398278171) (lf 1099000915765919782) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 801734195516096548) (lf 8389615707) (lf 8389615707)) (lf 123151745048604))) (node (node (node (lf 7305658333200028598407) (lf 1117005970372755534) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512784544503578646) (lf 1008901980485746734) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258181) (lf 1099000919389798492) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8117450191423830261802) (lf 3522847) (lf 3522847))) (node (node (lf 82209907356971112272592904) (lf 1080943082922786832) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 15637995657) (lf 136355548954736) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 9003001974662858768392) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 9002920942854914785348) (lf 3195219) (lf 3195219))) (node (node (lf 85232590957988797898440714) (lf 136347495383064) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132506252353681) (lf 81370236190740) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131093) (lf 936830091722620948) (lf 8121131093) (lf 8121131093)) (lf 878297594512916496)) (node (node (lf 26940786663461) (lf 963883575726948380) (lf 26940786663461) (lf 26940786663461)) (node (lf 9224371956382669815962) (lf 127550328922160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 891810587452260388) (lf 1056863) (lf 1056863)) (lf 107213658685480)))) (node (node (node (node (lf 1335429) (lf 107214598209590) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 8264961092519480180776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794719) (lf 945863680263340100) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1044946171204288548) (lf 8658034785) (lf 8658034785))) (node (node (lf 9597722763) (lf 136352529088632) (lf 9597722763) (lf 9597722763)) (node (lf 11585104751532957909018) (lf 8265123229802647207990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6912794663) (lf 747672307484622856) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 1044942872669356080) (lf 3424565) (lf 3424565))) (node (node (lf 10403094675) (lf 8855401004873196158992) (lf 10403094675) (lf 10403094675)) (node (lf 120410416439435) (lf 122608700391487) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 801717702841729036) (lf 16040943823) (lf 16040943823)) (lf 3195235)) (node (node (lf 778255) (lf 1117015860944044056) (lf 778255) (lf 778255)) (node (lf 51132995625029) (lf 1098959680724262932) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975)) (lf 13086703640))) (node (node (node (lf 4630585349) (lf 131952334995514) (lf 4630585349) (lf 4630585349)) (node (lf 96218677297294) (lf 1008898681950863400) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101305041) (lf 1044943972181205062) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 936839987327270950) (lf 3211529) (lf 3211529))) (node (node (lf 9731940485) (lf 927820693310242832) (lf 9731940485) (lf 9731940485)) (node (lf 1728707) (lf 1080987063388209210) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 9002758780282980319240) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195205) (lf 1098992666072973360) (lf 3195205) (lf 3195205))) (node (node (lf 10000416900) (lf 119852807454744) (lf 10000416900) (lf 10000416900)) (node (lf 131405666967695) (lf 936823495659749384) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014928) (lf 9002947933666353479692) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3277173)) (node (node (lf 6509830169) (lf 927837185984806940) (lf 6509830169) (lf 6509830169)) (node (lf 14430134471) (lf 122610311200804) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 9003056024455457079316) (lf 16712130745) (lf 16712130745)) (lf 92369915805724))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (node (lf 133053122240674) (lf 9150404811357684154414) (lf 133053122240674) (lf 133053122240674)) (node (lf 1990887) (lf 1004423677142073424) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 8560226090190170095654) (lf 3424537) (lf 3424537))) (node (node (lf 13892968591) (lf 9150368766067990708240) (lf 13892968591) (lf 13892968591)) (node (lf 14430101703) (lf 1015892) (lf 14430101703) (lf 14430101703)) (node (lf 7449960523) (lf 936849886690279432) (lf 7449960523) (lf 7449960523)) (node (lf 3342667) (lf 945863686236028996) (lf 3342667) (lf 3342667))) (node (node (lf 963870385950048390) (lf 963865983540641816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12396716473473078771728) (lf 891789698409218060) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 6567788569145960087572) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 56628540203047) (lf 123151745237020) (lf 56628540203047) (lf 56628540203047)) (node (lf 104576584825608357357961242) (lf 1004423674591936554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1098971775351734308) (lf 16846315739) (lf 16846315739)) (lf 136350381572124))) (node (node (node (lf 9739988966106397196292) (lf 123156241842260) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802102669491) (lf 1008901982364893230) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693605) (lf 5460866824533992112136) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 1044932977064558640) (lf 3309861) (lf 3309861))) (node (node (lf 114908697059469) (lf 9664364560) (lf 114908697059469) (lf 114908697059469)) (node (lf 1908933) (lf 8265105228598277226574) (lf 1908933) (lf 1908933)) (node (lf 1639378441600868458) (lf 6567707499954620760076) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359063) (lf 9002947964452679057476) (lf 3359063) (lf 3359063))) (node (node (lf 51129237069837) (lf 14362001432) (lf 51129237069837) (lf 51129237069837)) (node (lf 63228026200147) (lf 882786897200971796) (lf 63228026200147) (lf 63228026200147)) (node (lf 136355885498596) (lf 1062930883168043028) (lf 136355885498596) (lf 136355885498596)) (lf 10939924496)) (node (node (lf 57727649128487) (lf 119852807913500) (lf 57727649128487) (lf 57727649128487)) (node (lf 53332555816989) (lf 882803389875388466) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 1062947375842476068) (lf 974943) (lf 974943)) (lf 1008898686447255592)))) (node (node (node (node (lf 1335431) (lf 1080963977066709046) (lf 1335431) (lf 1335431)) (node (lf 1941675) (lf 1008898681950650408) (lf 1941675) (lf 1941675)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 1098992666072973348) (lf 17248952545) (lf 17248952545))) (node (node (lf 11476787339) (lf 79168729710608) (lf 11476787339) (lf 11476787339)) (node (lf 516143) (lf 1080963974449463350) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 882780298319003656) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 990900775847247920) (lf 3408183) (lf 3408183))) (node (node (lf 14161207443) (lf 8855446040869469945872) (lf 14161207443) (lf 14161207443)) (node (lf 1053962173196812426) (lf 630578720997998600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 990868890009862156) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 1319055) (lf 136347764326424) (lf 1319055) (lf 1319055)) (node (lf 46734814781461) (lf 6375735332) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8707745989688981749780) (lf 2039929) (lf 2039929)) (lf 13086916632))) (node (node (node (lf 2483200005) (lf 13087244346) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 8855446054063609479208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 876645) (lf 936859779543466058) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 1098969576328527910) (lf 3178765) (lf 3178765))) (node (node (lf 5301739535) (lf 1080943082922541072) (lf 5301739535) (lf 5301739535)) (node (lf 1459221259480481796) (lf 13825114190) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404841) (lf 882780298319101960) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 1062977062656868400) (lf 3342661) (lf 3342661))) (node (node (lf 10000416900) (lf 8321728536) (lf 10000416900) (lf 10000416900)) (node (lf 8191291231262545068174) (lf 1004423672310235144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731804368) (lf 765693303332306964) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3449251)) (node (node (lf 1843361) (lf 1008901980485435420) (lf 1843361) (lf 1843361)) (node (lf 9076798001593970114710) (lf 134148203995172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 101166210138148) (lf 16712114361) (lf 16712114361)) (lf 10939219996))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 3422855189) (lf 1116988373153038382) (lf 3422855189) (lf 3422855189)) (node (lf 1925315) (lf 990907373118521426) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 936842186350526506) (lf 3375389) (lf 3375389))) (node (node (lf 26939175854093) (lf 7896026197850478526480) (lf 26939175854093) (lf 26939175854093)) (node (lf 14027382981) (lf 136353804124246) (lf 14027382981) (lf 14027382981)) (node (lf 16846266603) (lf 7748515291257270468616) (lf 16846266603) (lf 16846266603)) (node (lf 3457359) (lf 990906279579582544) (lf 3457359) (lf 3457359))) (node (node (lf 1261021641035644936) (lf 12214255640) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16174948559) (lf 990868890211549196) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 6567806583544469602324) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 127005875314855) (lf 13825064988) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510733373595) (lf 107758515421232) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558109) (lf 108856349163556) (lf 70926889558109) (lf 70926889558109)) (lf 92369915953192))) (node (node (node (lf 9731907719) (lf 981902379597906006) (lf 9731907719) (lf 9731907719)) (node (lf 828762948696850582) (lf 12214501430) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15906709733) (lf 8117197971152999383048) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 108863999754288) (lf 3309863) (lf 3309863))) (node (node (lf 720655664502898824) (lf 9664692240) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1712265) (lf 1117005965608026190) (lf 1712265) (lf 1712265)) (node (lf 16175177957) (lf 9002677717688710758412) (lf 16175177957) (lf 16175177957)) (node (lf 3178845) (lf 9003002007648207601732) (lf 3178845) (lf 3178845))) (node (node (lf 10478164982626875818004) (lf 16643981336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102157552558725185994768402) (lf 909808494965243924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16645005540) (lf 7305712375291212873748) (lf 16645005540) (lf 16645005540)) (lf 963877532305375248)) (node (node (lf 57727112224777) (lf 1008923970718318620) (lf 57727112224777) (lf 57727112224777)) (node (lf 68725987057749) (lf 107764488331332) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 129754720993316) (lf 2105583) (lf 2105583)) (lf 878301994572759086))))) (node (node (node (node (node (lf 155655) (lf 1008901984982138926) (lf 155655) (lf 155655)) (node (lf 127555698237606) (lf 1117024657037197340) (lf 127555698237606) (lf 127555698237606)) (node (lf 12839366271999406669852) (lf 127558315606120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023663) (lf 945863679390810148) (lf 2023663) (lf 2023663))) (node (node (lf 11342585993) (lf 117660831416406) (lf 11342585993) (lf 11342585993)) (node (lf 12416639145) (lf 12214829110) (lf 12416639145) (lf 12416639145)) (node (lf 16443547845) (lf 6567707497755597504520) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 129754720993328) (lf 3359023) (lf 3359023))) (node (node (lf 1204243) (lf 9150512881256066826256) (lf 1204243) (lf 1204243)) (node (lf 58829979639883) (lf 8265123247394833252438) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 990868890009763852) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 8117513262709334491216) (lf 3408225) (lf 3408225))) (node (node (lf 270359) (lf 123151745450008) (lf 270359) (lf 270359)) (node (lf 120410953375891) (lf 1004418175557320724) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 9002812830075578630164) (lf 7986667575) (lf 7986667575)) (lf 10938974232))) (node (node (node (lf 1335443) (lf 1335354) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 123156577386536) (lf 26941189349415) (lf 26941189349415)) (node (lf 70925010313297) (lf 909835982755938374) (lf 70925010313297) (lf 70925010313297)) (node (lf 3195139) (lf 1062977062656868388) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 1116971880478343184) (lf 1155085) (lf 1155085)) (node (lf 565315) (lf 16107044922) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 747672308155727880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 990902974870536240) (lf 3391803) (lf 3391803))) (node (node (lf 1220629) (lf 1116971880747565072) (lf 1220629) (lf 1220629)) (node (lf 44535523106831) (lf 74773166424072) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225898279995991998988336) (lf 882806691430170636) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3195245)) (node (node (lf 1826959) (lf 963862685005709340) (lf 1826959) (lf 1826959)) (node (lf 64327135043605) (lf 122608834625572) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583272) (lf 8117504222524730900500) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 123158389325848))) (node (node (node (lf 13221568645) (lf 1597524) (lf 13221568645) (lf 13221568645)) (node (lf 1369155862660497448) (lf 1116985074887098408) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 106994141370981130044981282) (lf 1044946171204460618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 1044936279760633894) (lf 3375377) (lf 3375377))) (node (node (lf 9731956871) (lf 7600815242275805528080) (lf 9731956871) (lf 9731956871)) (node (lf 56630687948871) (lf 136353267253326) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 1098953083654111240) (lf 16712081641) (lf 16712081641)) (node (lf 3293511) (lf 9002920932959310135346) (lf 3293511) (lf 3293511))) (node (node (lf 5838659603) (lf 1008898681950502936) (lf 5838659603) (lf 5838659603)) (node (lf 62128917192783) (lf 1099000913752653832) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 936830091722522644) (lf 7718199347) (lf 7718199347)) (lf 3375485)) (node (node (lf 417827) (lf 927841584031383580) (lf 417827) (lf 417827)) (node (lf 16644833494) (lf 1004413778718703654) (lf 16644833494) (lf 16644833494)) (node (lf 9445854497302812360888) (lf 1044926379994693668) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 113262784528412))) (node (node (node (lf 13355835527) (lf 1008919577168183374) (lf 13355835527) (lf 13355835527)) (node (lf 169332575715348) (lf 136351119769646) (lf 169332575715348) (lf 169332575715348)) (node (lf 1876069) (lf 1044956066809110620) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 9002812842170206535722) (lf 3359007) (lf 3359007))) (node (node (lf 44533509398541) (lf 9664151568) (lf 44533509398541) (lf 44533509398541)) (node (lf 14027382921) (lf 131956428636256) (lf 14027382921) (lf 14027382921)) (node (lf 16846250187) (lf 9002956938666584981512) (lf 16846250187) (lf 16846250187)) (node (lf 3244369) (lf 1062977067757174888) (lf 3244369) (lf 3244369))) (node (node (lf 3959660571) (lf 475160) (lf 3959660571) (lf 3959660571)) (node (lf 16175079633) (lf 122605478903828) (lf 16175079633) (lf 16175079633)) (node (lf 8389599349) (lf 882786895388868628) (lf 8389599349) (lf 8389599349)) (lf 107212047581200)) (node (node (lf 8486322021408760414342) (lf 16107044892) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8191345281055680184474) (lf 122609640030256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553884) (lf 129749620228132) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 12215148598) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 95668786282536) (lf 1400875) (lf 1400875)) (node (lf 1810650) (lf 1004413780731969604) (lf 1810650) (lf 1810650)) (node (lf 8658067569) (lf 1098986069003108388) (lf 8658067569) (lf 8658067569))) (node (node (lf 5033271307) (lf 1117015863829921888) (lf 5033271307) (lf 5033271307)) (node (lf 136351858475176) (lf 8265105215404137693238) (lf 136351858475176) (lf 136351858475176)) (node (lf 7986815079) (lf 8117233999950018412552) (lf 7986815079) (lf 7986815079)) (node (lf 3309873) (lf 936856480001851440) (lf 3309873) (lf 3309873))) (node (node (lf 5570256915) (lf 1116971880478834704) (lf 5570256915) (lf 5570256915)) (node (lf 12175328519691862294538) (lf 1080987064193646688) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 8560036924712169029644) (lf 16175194343) (lf 16175194343)) (node (lf 3514795) (lf 9003002015344788996178) (lf 3514795) (lf 3514795))) (node (node (lf 778267) (lf 1008926169741606936) (lf 778267) (lf 778267)) (node (lf 1089988771729391762) (lf 1044957719029415956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 990893083024130068) (lf 16712130743) (lf 16712130743)) (lf 100066497314840))) (node (node (node (lf 872488965) (lf 117660831105082) (lf 872488965) (lf 872488965)) (node (lf 91277957943849737030778894) (lf 927833887852838952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12987084341976450695200) (lf 1004418178912763974) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 101166210220070) (lf 3293443) (lf 3293443))) (node (node (lf 1206973497100812292) (lf 819734300642738192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1614019) (lf 1117005965339246650) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 7674593206973476683784) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 990906273405468720) (lf 3350935) (lf 3350935))) (node (node (lf 1677893637) (lf 229400) (lf 1677893637) (lf 1677893637)) (node (lf 100949364644900102929432590) (lf 891787499385962504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347177) (lf 7748515293456293724172) (lf 141303419347177) (lf 141303419347177)) (lf 3457393)) (node (node (lf 2214830097) (lf 92367298560028) (lf 2214830097) (lf 2214830097)) (node (lf 12618104422856248672326) (lf 115455096930340) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130805) (lf 9002956945263654748180) (lf 16712130805) (lf 16712130805)) (lf 8321785880))) (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 7896026214343152943150) (lf 3959873587) (lf 3959873587)) (node (lf 1876163) (lf 945870277333106768) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8117459196424061763622) (lf 3490065) (lf 3490065))) (node (node (lf 13892706443) (lf 756683910557270032) (lf 13892706443) (lf 13892706443)) (node (lf 12027736546106338197510) (lf 15033172052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063144) (lf 9002812823478508863496) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 9003074055346641010738) (lf 3244363) (lf 3244363))) (node (node (lf 12282159239) (lf 95661404307480) (lf 12282159239) (lf 12282159239)) (node (lf 1513271053890756686) (lf 1004393985764278284) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662515) (lf 1062930883167944724) (lf 16443662515) (lf 16443662515)) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 1116992771199516700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 67626206978123) (lf 93464864096298) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 882798990016725028) (lf 8389615675) (lf 8389615675)) (lf 123151745310748))) (node (node (node (lf 1122313) (lf 113262784905294) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503480342) (lf 8265123225404600696878) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258149) (lf 1062977062656868447) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 9002893906963499352106) (lf 3178789) (lf 3178789))) (node (node (lf 82209907429036952849072140) (lf 1116971880478621712) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1712325) (lf 16107143280) (lf 1712325) (lf 1712325)) (node (lf 68727060930667) (lf 9003056017858387312648) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227987) (lf 7748569367438147846212) (lf 3227987) (lf 3227987))) (node (node (lf 14698111123) (lf 8321974296) (lf 14698111123) (lf 14698111123)) (node (lf 1080987069898670224) (lf 122605479002132) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389566549) (lf 945837291111579668) (lf 8389566549) (lf 8389566549)) (lf 819744752043212816)) (node (node (lf 22542605918217) (lf 1008919572671741980) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810525) (lf 129749620613168) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 909824986230177828) (lf 1007735) (lf 1007735)) (lf 963862690173468712)))) (node (node (node (node (lf 1597573) (lf 963877534855512118) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 8855256902879259574312) (lf 11745452171) (lf 11745452171)) (node (lf 778331) (lf 1004418178778546244) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 1098989367538040868) (lf 8657969249) (lf 8657969249))) (node (node (lf 10403029131) (lf 79166716444688) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751532957843482) (lf 8855446061760190873654) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040927463) (lf 74770012209160) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 1062957271447273520) (lf 3506485) (lf 3506485))) (node (node (lf 12013707411) (lf 963849493416689680) (lf 12013707411) (lf 12013707411)) (node (lf 1053962173398212802) (lf 122609103093823) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 101164465389580) (lf 16040911055) (lf 16040911055)) (lf 3228003)) (node (node (lf 86441664369572614215221262) (lf 123153624596504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327672045651) (lf 1099000914557960212) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943)) (lf 1335320))) (node (node (node (lf 1409392645) (lf 136350381572154) (lf 1409392645) (lf 1409392645)) (node (lf 130853629149350) (lf 1080956277062533160) (lf 130853629149350) (lf 130853629149350)) (node (lf 17248821469) (lf 1062958370959122502) (lf 17248821469) (lf 17248821469)) (node (lf 3227913) (lf 990883183661023270) (lf 3227913) (lf 3227913))) (node (node (lf 79174300680324) (lf 79170474573840) (lf 79174300680324) (lf 79174300680324)) (node (lf 1613893) (lf 1117024657037197370) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 828755799051681800) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227973) (lf 1098993765584617520) (lf 3227973) (lf 3227973))) (node (node (lf 10000416900) (lf 123151744991256) (lf 10000416900) (lf 10000416900)) (node (lf 113813078204559) (lf 945830694914506760) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 9002956940865608237068) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619)) (node (node (lf 6509830161) (lf 95663149137948) (lf 6509830161) (lf 6509830161)) (node (lf 16577650899) (lf 127550328922148) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 9003074038853966594068) (lf 17249018101) (lf 17249018101)) (lf 107213658325020))) (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (node (lf 1089971177395601554) (lf 819750798014988334) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892547) (lf 1044949469739343952) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 9002956955159259398182) (lf 3473689) (lf 3473689))) (node (node (lf 7600842263877932630150) (lf 819734300911386640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 14430036103) (lf 119861129461846) (lf 14430036103) (lf 14430036103)) (node (lf 8255266891) (lf 945857085945036808) (lf 8255266891) (lf 8255266891)) (node (lf 3359055) (lf 1062957276547874884) (lf 3359055) (lf 3359055))) (node (node (lf 10330320810210796666888) (lf 1008901980485435416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12396716473473078771728) (lf 1004411577950584844) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315699) (lf 7231871355800711905300) (lf 16846315699) (lf 16846315699)) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 131948912001052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510733439179) (lf 1044928579018416170) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 97859890708516) (lf 16846250203) (lf 16846250203)) (lf 136352529055772))) (node (node (node (lf 9740061023700435124228) (lf 123158389325908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107859607) (lf 1080959576402952238) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564549) (lf 630578717038575624) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 1062947375842476080) (lf 3326245) (lf 3326245))) (node (node (lf 88520417976457) (lf 123154966773776) (lf 88520417976457) (lf 88520417976457)) (node (lf 1613961) (lf 8265123242996786741326) (lf 1613961) (lf 1613961)) (node (lf 1639378441399517284) (lf 7231790286609372577804) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424599) (lf 8117513256112264724548) (lf 3424599) (lf 3424599))) (node (node (lf 51129505521677) (lf 14630469656) (lf 51129505521677) (lf 51129505521677)) (node (lf 63228026216531) (lf 1004410478975811604) (lf 63228026216531) (lf 63228026216531)) (node (lf 16645005554) (lf 1098959680723877908) (lf 16645005554) (lf 16645005554)) (lf 13087408144)) (node (node (lf 57727112241161) (lf 131948912214044) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725718605909) (lf 1004411580500721714) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 1098976173398310948) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1080956280485314600)))) (node (node (node (node (lf 1597575) (lf 1080971125167358006) (lf 1597575) (lf 1597575)) (node (lf 15906201741) (lf 1080956277062320168) (lf 15906201741) (lf 15906201741)) (node (lf 1827035) (lf 1062957271447494724) (lf 1827035) (lf 1827035)) (node (lf 2105585) (lf 990907372917112868) (lf 2105585) (lf 2105585))) (node (node (lf 13624270987) (lf 9663873040) (lf 13624270987) (lf 13624270987)) (node (lf 1515681) (lf 1116992771468492854) (lf 1515681) (lf 1515681)) (node (lf 16040911015) (lf 936823494652755976) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1044943972181000240) (lf 3424567) (lf 3424567))) (node (node (lf 12013756563) (lf 9150593946049359642640) (lf 12013756563) (lf 12013756563)) (node (lf 8634058124478159274122) (lf 666607518017028104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 1044912086343614476) (lf 62129722695761) (lf 62129722695761)) (lf 3211625)) (node (node (lf 1826977) (lf 783718697226534940) (lf 1826977) (lf 1826977)) (node (lf 64327135158293) (lf 12348809252) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 9002893894868871446548) (lf 66528440393833) (lf 66528440393833)) (lf 117658683621400))) (node (node (node (lf 4630683653) (lf 13825761358) (lf 4630683653) (lf 4630683653)) (node (lf 26941189333009) (lf 9150593959243499175976) (lf 26941189333009) (lf 26941189333009)) (node (lf 942181) (lf 1004417079669555274) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 9002812839971183280166) (lf 3195149) (lf 3195149))) (node (node (lf 5301723147) (lf 1116971880478375952) (lf 5301723147) (lf 5301723147)) (node (lf 11953940565910645915652) (lf 117661569302606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257833) (lf 936823494652854280) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 1099005860212703280) (lf 3162439) (lf 3162439))) (node (node (lf 1220740) (lf 783718697226534936) (lf 1220740) (lf 1220740)) (node (lf 8781650092566125297806) (lf 1044909887320743944) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011597586640) (lf 81367081975828) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3506553)) (node (node (lf 1335331) (lf 1080959575597105180) (lf 1335331) (lf 1335331)) (node (lf 1843415) (lf 1004400584578973734) (lf 1843415) (lf 1843415)) (node (lf 17249018089) (lf 882796790993436708) (lf 17249018089) (lf 17249018089)) (lf 13086703644))) (node (node (node (lf 10134560903) (lf 1335420) (lf 10134560903) (lf 10134560903)) (node (lf 7852154917) (lf 95665833590830) (lf 7852154917) (lf 7852154917)) (node (lf 1925283) (lf 1004423677276291154) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 990885382684278826) (lf 3391773) (lf 3391773))) (node (node (lf 26939175854089) (lf 8264961079325340647440) (lf 26939175854089) (lf 26939175854089)) (node (lf 1630405) (lf 14362312790) (lf 1630405) (lf 1630405)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091)) (node (lf 3490127) (lf 1044949475108126800) (lf 3490127) (lf 3490127))) (node (node (lf 1261025489527685128) (lf 1008906378532012056) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14027448465) (lf 1004423672578670604) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867123) (lf 7231889370199221420052) (lf 68727597867123) (lf 68727597867123)) (lf 10939293724)) (node (node (lf 100617059360903) (lf 688156) (lf 100617059360903) (lf 100617059360903)) (node (lf 138003542139035) (lf 108858027065392) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 111055640854564) (lf 68727329366109) (lf 68727329366109)) (lf 107213658472488))) (node (node (node (lf 11342520455) (lf 1008923975214694486) (lf 11342520455) (lf 11342520455)) (node (lf 1107986675685277862) (lf 117659958689846) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443580645) (lf 9002641686692668473352) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 111063023042608) (lf 3326247) (lf 3326247))) (node (node (lf 7674566190327676371080) (lf 927820693713305616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 15638077577) (lf 981902372551442516) (lf 15638077577) (lf 15638077577)) (node (lf 131957302051044) (lf 747674506507878412) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244381) (lf 8707908145663846449220) (lf 3244381) (lf 3244381))) (node (node (lf 10478164982626875817996) (lf 1015832) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438002440724053245970) (lf 1004413777510744084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 7674647256766074994708) (lf 2023543) (lf 2023543)) (lf 1008895936393117712)) (node (node (lf 57727649128457) (lf 1008926169741606940) (lf 57727649128457) (lf 57727649128457)) (node (lf 53332555767837) (lf 108863999959110) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 134152767569956) (lf 2105567) (lf 2105567)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p22896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3a446a78e961a9a349c74b0d251c563aa87148c5f1d5431746f58eaa1bd236bc7550dad1a963aa86a48d371d5434d472d8e5a1cd2380c72d0e0105b639b816c8dff1cdc37f46e78e6e1b9a367c7370d9d1a3639b868c8c831cdc32046e58e8a1b92345c7450d1519b63a1866c8c471d0c31146eb8e861baa2fbc75d0bed1c6e3ab85f68e331d6c2fb47178eb217da38ac7530bed111e38b84468e271c54223466d8e26111a335c71b088d19a638c8446832f19ac0cb46678cda065a32dc669032d18be333819682db196c0b6400d8c5e0032315c62b0019189e313800c8c47188c006465f8362105421887070e96197c0b3817d0e92173c2f287050eaa1a9413082949faf01347e8429585320a5214bc299052d0ebe20c83ae876310641d843b388320eca198c41b06610cbe20d832e86170aac185430f85560c3a184c2ab06110e0615683809fab1054217442b882a10aa216c41508593ef61578fbc9fa706f47c44fa183923e82789c2af1e253eae0e58faa9f530ad47d4421589b208527bfc1b91efd3dc61598f70872715641c94f5985663d6279ac2a71e693d5614c8f549ec30acc7b04f4d85523d32799c04b1e650d0e211834287cb107c1f24fd1855e0b0a18fc2b3063d0c661598318862f0acc18b433d88460cf219dc42306750d06211834087170ad41c541e78392079a0f1c1c903c507a60e481e884a70734129438d856a0e320f0c1c903c10ef621083bc84b7073412d4255839a095212cc1cd04b108660e5821885b70ac416d431b85660c6a18ec2b306390e4615a839087db107c1f643e9883e0fa21f3c41f07cd0fae20f83ea8873107421c4fbb85623eea7cfc2b51f3d095e0e682569f9f01343694fcd8a2614f27e5c10300ca07927e4c15b1f8f1c2432ac73d0ca93f160f081e7093e08e27e1c23501a203240444fc188fe133c22a85748df31c3c37c469f8e7a1a7a72bc5130a6d35666ac8e569f7f128c24d85c69f7b12141614fbb80d6129416d4fb981a2033401542bf854e0afa724c457003e07921c7c2b5071d35667dc8d59074e39227dcc39f0736355a27cc0c909f13e660b3817c9def0e7c77b4e0982e203140d446658c2a0ffc7d985d383621c440be83d58d6219920b5c16b0ba60dcc1ea4e079f32381c6a083991c1110ce20a84329f6f143c28684649f6b1c2439dc73d0e753ece20a81b107fe10ba7d8c49b099d3ebe030804501113c3e6d98efd073a3c3a1c7c559071d395e6ad8e57073a393275bce991aee0e7475b438f82460e3a7d6ca39131601cc4874fab856613ac23246858d5e1a127d4c11907213e9e00b801f01113e9600d80889f47108420e83c69f4301840f34f9f883e10841c54f9d8946127c3054f9b856a04641c74f999f3235241ca8d4a9f330e8c1ce8e1e9f2f0ad41c74f958e4218e638186389f273a8c75583231d693e467758eed06463bd27c7c1c90936078a7c6c0bb04593e2e30685670bc90aee15382ba9f1318841514f8788da0afa7c2cf851976039468b4f8581ce03a463c4215838a024c10a42c188e60b0235dc7030d753e0e24185748bb3114c22a85d89e33129478c4f81826605f27bfc0c902013df6153847305793dee07288f69ecf0ac4211842105b517060dd8f668b6716cc2e0860a9ef3024c1094f019ef211e423a8f009ef338342388e0e9eef07e40f98dbe9eeb376c0f78e309de73dd477984771e193dd623884731de90e4e091839284db0a6c13646358c6a1ad27b9c0350579019e158806701aa0b6a7b8c09b063123ce1a6834711e51a1e3aa86869edf34fc0f78d529edb1c1c7b5c74b0cbd3da60dc8f678192040a7b2cde11c6a07bc65f4f6389c6146a0f2c1c903c93d8604d831a9e33072478c4f5f8c360a241514f5d89ce0c6c18b80230baa11927adc47f0b76133a082c1b902090cfe21180d5067d3d6604d831c8e1b1c3c3864f578372040a7aac5d302d60a527a9c1bd0545095e2ac812304ad3d460648f4f837203f27a6c49500b60b427a5c1ef1e933c5c7a3c0770ce218d63a286349e8b144c29d4f438e5219ca7a0c6f50eaa194279fc1fd1e2d3cf631286b29e7707ec78b44f7857a13dc79bc6b70e531cdc39446819e6e1a0279cc59902a60a02365c6cb1e6f1d0c35941cf8076071423d81ce9e6b11dc01f83a705813cce230844d05853cc6297852b0c153cbe0a2858302be16a4796c6590e1e1cfa795c5110a7514fe0ce819b0476181c14144f98a2608ea09fc29b0286161413785a90d361d5439c4139827e004c09c44f585663caa21ec4f9087a13d229cc5390bfa14fa795c4eb014a0c6a792c115022606a233ccf250cf10cfe28c833e9e53108c28c83428cff108c19f46338c6619fa793c67d0d8f1c0c36346bf8e861b2a312c6250d7d3c963a1871c8da70abc3694dd189a613446e846f18d821b32316c62d0de11c7e24882ce8c5318a438f46c18c521b02392c4f70d961d0c3924f2389ee13cc30785288da7121c16146318c621b4a790c7430cf13c7e08c813c8c9b1c2c0a8c7310c9905360a6815100553c760a7814b00553c6e29d847d0a793c6603581e68afb1a943aa87468aef15f422685769dcf14942918ee69e2f07040e74f1580ca01a40d44f1380960b0a63bc049027931d663b8c75005e00cc6784c7598ee320401c8c7498ef00c401b803d18ed) (ReplayFast.packedGroup 6 0x436e27f90d988b615d286bc25504a6115400d81e8a1ab023405750d38d660af2868c041201f403c15e50cf8cee3c5a866c4eb014a0862865c5210961432637c8718a18f136418650c5801e3f42861c4a500d607a2860c4df1eb142fe00c80b6a17b124416550bb87ae3d6285cc4871e2542de32c815aa16b137c27f50b389023c4a858c54f04a913de23984f6a15f10d420850ad8c8219ca855c54d215311fc2bc50a7892201541684f9b876a3e6a852c487008f011c7e841e180c207827bac3651ee9428e14c85cf0e29428602082b9201f403c78b509f8396072411b509d8c32132429b45538aae154a84dc5cf0bcd42666c58ee304c637e280dc0c32035415e0db80bd20ae10ca84bc053006a01e431a82baa12b160c0a28615036a056c32886550cb21bd4384873f076610cc2d482c5068a12a4181504f8c22413a849c0c5018e00aa848c1670b9e0a5281ec1bd2079423e2c3814904dd42360dc9085851a4212845c40102fd42260a285830761421e34f86a8a0ef086c83b4f799ef217a2842c61b0545420684090851bf607e4742508583fe07f46ec5081997633640fd8c9a8e2310cc84086a30e21420e17d820c9fcf06c40b483f51fce3f523adc1670362405c2e7875aa103050c2c2826e9fbf12ac7ef507f82a60ef249ec3f3127941f60da815ea0f7160c2d24121828641d208ec121023a06a283cc97f080224ba83bcf5105fa3dfa53fc143028a29fa83ac615202706d4809470f850e1c3a839c347158d2bee8398b0d12460d2457d5073a0e60d341a58af8a0e7247c1a38906a0e3146406a8340a08b05248225031a0620af2806c8fb15d20d34576464d8a9e15e2077c0bd035e0d2480b864d01dd1a860a48587032e1a8413640df836e403407840dd82ce0a640d780df02f6037407181578cb619540ab40df8cc2197432a862f01be055a837c05303b108ee28c823aa0db08d40d28284a0d70b941a15043a08623ea834c17d031a055a832c12b035a05f282fc2431381410e821905f20c9419e32c86a0a0cb27a40d7897d150a2aa4831c12b20c3093c81cc5cf02ce0a5481c817ca087410c576505f93d2100c569505b84be331a821d05b1fa60a1c51589e9048a15dc09c904315a54176574840113d1416e574834d1552183c32f89e8a0b3184432f5057865a1b7636e870aa0ab093c7aa505387fa06d4827504b8292412a828c11704a5413e7ea904d9ef21792825c4190532161c127826d20931a8c2fb4f878c223e1a823c2b505660f9a11dc0d5047541162c3826ca08715bc0998d76a08315bc0998db29fc33f840bd46e18cce1b8281fc16f035140f631084388c870a1c15185fb0bfa190a81dc3d502fd40e633186aaa06f141c0e8873c8ea3059c2e7875102fd40d632a865aa0670f542f2465f8802197a791c2990d4a18bc14a8141049a0a02395c1a307d51c4e31487128c87076c11d81a5050518f60e98e2e8a0718f4321866d0e56140c791848f0e293f6606a8fd882cb02bc32286bc825304a40b25031896640be31486b4a05b087c7a2502b80963ef202ec04500ba00aa814c04500ba0222813cf791fa940960d18102a04701bc181502182be192e32580f0a03f10cc7e38160a03b1644305501b8a160cb22a9c5530c1508ae285822aa03318a4338501788021844218429782ce173c14b50158c3e14f237bc7170dee0eca809c4331f8e057a808c06f03a20822325c6550c95403e33b86bca01b1934219500b8d0e191a804c3671e89020604080b50209401e265853c82cb05940be500584420412801c4fd08c9400605a80b300553ffe20883ea9ffb05241d94ffb809202da7fcc0c702051d462f383d587aa1d427fbc08702093fd626585389fe7032c0814ff180c207927c3cf8708613fbe24d81e49fbb05140af45279fba149a7f6c2d506793fae096817c9fd3032411c4fe79eda05fa7f2c0c91fb53f8e1b484389fc33dac3294fdd9fba10ca7efc5050a513f7638687329fb7144c11c4fd98a3208e2116c50b04593f1627682229f1b18b435c4f878bce3de639a87068cd707dc6f2405f8d0a19aa02ec05d00be06a27bbc1970e313dd628883409ee700640444f5d817a03c27a9cddb08ee37a27a5c61108023f5279dc39b1acd033606682349c130dac29c475d8a2608da3adc2970d5a1c423acc6a505291d5e091855904b11d56007801b027913de15384f68ea707247e2474b80663d2a3a4cf771ee910be30a842e8e8b107c704416b882e05aa3a1c0351f0d0b0e15982c28e7b0a747c642c1854e0b0239bc2a71ee51cc626c8f788e3f187c29d470f8c3a3d4a381c2a90e3d1b7e1598f5c8d6311bc79d422b853a08aa109c1c504250c4615583108863105421842cb85520b2a168c2a905a109be14d826e83b3070c0ec41d78386075a116c29d04590c36155830c84d70a6c135429385320a4a117c29d045d0af615382bc85730a9c15c437f855a0dfa166c2a905990b3e15482ce85a70aa4169437b855a0dea1c1c2ad07050df6156837c865b106c19646678d62199a356c6b10d591a8e35886a28d331ac434c41978e1e065a331c70f0cc51abe38786de8c9f1c3c32746598e1e196233bc6af0ced191635786448c771abc31d400d8e060032374c7030dd1190e38186428e5f1cc439746dd8e621b7234ac73d0d291bde39e86f68e6b)) (q (ReplayFast.packedGroup 6 0x2ba0bbc6e10659038601d817701c202b20c4c3450605055e3598f21007607dc83781d7091e030c35040bf962e00ec2368395057e1ad431486b31e42189422084210826108c2e883cd017e43ec6148fbb178e014c0fb906f03ae425c25986350962161428381430b42036c0708f76817f2c5c1ca8413091a14241e685d1007611b41ca82bf0d721cb435e86450d661bac312844307e615c42cf85a10e2a1c6438286af017e0cc40ab83ad06fd02fe0c480bf059610ca0abc6af032e10a419640c18426051c6268b170592002c01d842708da0e5415f86b90e5a1acc3758625088a110c22082a7082617742e883cd05d630a40ab850906fe0de41d583ad018212341f985710b421c6417e8197085230fa246c41d159d0dfe221844106fd0b2e01d83f50919055e1758c2900de2c5c20e841308460b2c16783ad00ae0bf461f8ac312e210a40ab45dd807611b41ca82bf0d661bac1c08107076512361a480ac828f110c10982c900160e5401d842708da0afc35986eb07920e041bd810709b2134435a86290882051c1d9848d0bb62c9410e8b428bb711b40fe84b2891b107420f8ae1212a25da1d9c045026909961a480bd01bd051e10982c900160e54221803b084e11b415f86b30dd60f241bd8381028e44cc20e841f130a2c0413281b5216e1a5a005d115084e303c6128c1708d6150c1e48397091a176c2ee800b07662e8a005c3c90556321c36886310c5a19a400583808bbb1084211849309222f147dd8c0a8bb7303c20f842305d60bf4605912718250ece58a84270b3e168401c83970a8611ac59681fd0766433c37943b389aa104c26b87190df21c341e4808f083a107c211837b0702001c0a3810f07660b141818345091e10cc88f8af6891f05dc0708637015912366129115182e109c58a84131746070424684d109b2308410e8bd2891b0e5c1e4854308d60aac64386d10c621cb431686690ae20dec1c0848d091e12442ed85dd028e1bda2ffc3d1079e3dda1e9c42108462f347dd8c3a86eb445462f42c984260b2401c8bb4859331b488a8c5f0a86109c2358c45011e0dd41e9850318360e6c210841f08462b2c5668abd057e0de418382c90d65140e0268fbc86eb445462f808f055631b421386090bfe108420f8c6b06ea315429a851f15c62b6c1b98ad086eb445462f846b0842107c17782fd18362cf41cd873715962b3442183750d650f4e0e08bb486ef2f2c7dd8c328427109c4fa8fcf227218141098c1a86eb0de431183751866015417e8b3c86eb10842118fbb17960b9c0298b3c85931afc15582c90619084e01d842708da445c62f808f0556108420f842304262b2c5668abd10860afc1bb8379060e1acc164c6230cda013c1648c72842700ec213846d222e317c04786090bfe1074210821318d6434c1e9837306ea2b6442485030a6e2b6a281c4d116360aac20e84130846147428f86170a423154215836f0e0a1c2c06c872f0a064402869c4d108da0c3c2f0c6bf21a5084e88b8c5f0aba13b42f082131769178620e842107a60dcc56c8adf0c2217843a7870d1f662782109c21d17aa084c5f54605a272023c302846d007644dc15e86bd0c8a02c4572c41d083e0fe489a4605a22e181420e841f182e0f248858ae107fa2b9289cd117188231146078395226f107420f8acd159e0fcc56a49f5a22e029c0d3819f083e2e2c5bf8b87079244dc4fa839516ee429459082ef170603fc07288b8a26f2dfc5c59117170e0f24302910b083a107c89ac3ff15c12dbe0fd8b6ea2670f2487a51318c5212b2639c48b1ece30ca603c41f08463dc25c7c41f08462b02192c1b50cce0c9231bc63700ed109e5c7841d0842301c1e34325864a109c2fb4bb980b6125416749018842107c211890106e6240a5c7cc73171e098c5dc512f9f6a16a25c7c139171d44b67e48fd4a2571b2c1605129822e0962893c3231581449620f8acca24703941918902a24318148854c078b7a301a18fc41f08460294275831ea23f0eb41d5832b06523dda88ec34712f5030605f80c10c45446e39d85a8926b013409d4641926a19044c78401132119061fa83fb132d08ae061822a8c6f190431b5119844e075a88ac421083e445288bc54d1f3d445608c838c96af0ad41c94b4f96ae3eec5a75113883e108c888c4df062d443e20e841f081144361ae8340885f10541fe8565085e24f67da85a4926b24d449e8936a05f40bc25850cb83fe432a877c05b03ad326624d907e990f023c87746d58d4e0a52342c68504be09846404685990e098c64c437f86fe001c168421389b2023418786d50d0a191433b8213015e08fc78b510b86e20fbc1f283c91599442622a81e6a20f137c18d510588d243b480c8f16a20707fc6f45101811e02ba87fc4d10a3e13ca87ec08f09a20c3287dc49100aa0b3a83fc27103cd41be249906e8e4b09c412d468d8b3241fa33dc08f09a21c94186424983ae0924346867aa1f30f5c7d450f78e7216a287ac1110a8e0e02879c5bd0aed43c60098021016d43be1e4830e9e873d0c27950ed8922147c25850e9892243a2875c0771f2a12c2874c5250961439e24884b08de31bc41864635806a0afc31a8076a1cb1b1c33446818d020af2871c0350c761af415e465b8d3e196a870c45309fd12be31484aea1b7120c86d50df828a41ec86ecf2d02b5) (q (ReplayFast.packedGroup 6 0x24e44cd848d13111e7e34a86608e8306d42c281430c2a1e7a34cc6990e811e7e21987090caa1a7c39d83ab02b609842d242cf82560b3a3a5c60d0ace16923a1c6150e6306d4219472f9b9234ec396c2611b751c660a190128df309dc0f3463580aa18d237bc3690b811bce0188c9c89ef134c27b46ef9f9210ca370c43302623f2236ec5850b491b460ad818d02f51b1e24984b08d433c9409a46699f2a01da318c1b90545189e1af81028c0b181421946238b0a16a2302c7090b0a446a2ffc03521c601da2eecfb50865174606482348b430bbc244459f8332068c07e4571a05e0af22a2c7390b4914260da901e885f183421744f188d2432a26ac34920ad12ce0d8908a891f1844829448d88064102223c0391e2d111601d82be888711a4876442988d243fa0d3c47b034d0fe630f82a287bb07dc83743d38a2244321e8c1b1202d0a9e1538742879f071439843cd81963dd21e5c199034604021e4c46d0e6d0ec64738aa506922a821d7ca210692289a1d6c4970932182a1d5c58504d90e4e04c809504710e0621886dd065d0dfe010801301f602da1bcc6070c06156c7db4331866209741318ec8866336a412f8d7e86530ca412f825d1b410ca66be82631d890c9e1938ecd04c6360a193c25f04ba36d2192c423019606a2187c79f0f421192183c6ff0ddd0b4649d813113f10b3e1b983f91b550b2e12782668593369c70c82631e110ab628a84648427028c1ee831c83af107c81f41c783760db408041c1836205f20bfc1b102fd067e30a907a8313091407841778c2a3f9a0bacc6d04be2fea0abd0fb00b31b1c33a405180660162005c491092612a40ab83d30312001c02881750016012412f80c102ed0626248849302ae067c1e941778842108c0c4415782ae12442498176833f098c005418997ee3eec5df41778842108c6008fbb178105d62108423169d002e21084230015055e2de8fa2828f18ec3644051800e109c5a58b6700a22e4c237902b02ad01460038b4b083e108c0bb8b67038206240ba8b97028e109c028846f055619a435d819f17060bbc5bb81a780820af20cfc18900a22e5c0a382ab088e1ca428f84f10bbe443c5c54175884e2d9c2378175090e055e0ab8b76831313442698b7f063e2daa0bacb67000e2d2c21381751e262dda0bbcf7116fd05d6237815780820af435e867716de3c5a0a3c421083e150c2a28b8716ae2dc2087c56d160904361138248820f008409a40ff80a61d2a070c6bd0c8a435206dc2670d2a1aa2003c0072226001c18f80a70445030608b8134817f00e435840b186462ee2056d1310d6901e60228fa5027501d6249805303ee075a02cc46f1e7d015e2378f168017124c2488b991f762e9a004c2ad07361d0a003d10f084e084c0038b8b16fe00245cb8b8b16ee002c5cb8b8b16ee0e84892400b80a20e84235803b057e1ae439686bd0c8a1acc312808f05562c4c2108413083e0f241e78b87056a0e4c5b881c70a8a002c2cf85a10cda135418387190df2015c1d783b100b20b3a02bc41d0842108c57a83f513d901462108423092612445b48fbb16f5002e2a2857107f602c2004c42700122e1c1e482ef1706029c0d3819f083e108c16f82f716f62c8407f912280130abc04782ab0842107c1c98b711f3e0e340e38455089a041c00d80471ece0bbc5908b7b170600bc19180550c4e1b0487d40078426029c0d3841d033e107c21182c9000e445400482ef05be0bdc07f800b18a230bc59c832301ca23fc48283f11205002e10982c9000e0024177800b072e316c05381a7033e0b7c17b8c3b01fe2d1c19180e51201002e10982c9000e4484004c009189a44546208397162e029c0d3841d0842067c209841f08460bbc61f82df05ee30a459980ff01ca23fc450890d1216242419381450ba20f341d58324801344546208c4d0a86109c2358397055a014417788430cd21b1c31c8009090a312c2ef8ad4801330fc58b80a7034e1074210819f0826107c02382df166603fc614802f01ca242402a90fb075a0eac1938075121a242c1e683cb0649001e1648213084e445400582a708da00ec0038009188231341ca8543057e1acc028866d03822eaa028c4210846124c2488bc71f7630a2004c03b084e11b415391150842104c211808f00ae2c64632805107421d0c00486b30d7a1ad43128f210d7e18ec3228629061e0c3407083cf015a01e46178fbb1792124c029906f03ae425c25984b10b0a141c0a185a10bfd01e62488055065201e416840ad83fe2f9a02bc03b072a321c36582be80a3109c236911518ca2ce41d082eb057e30bc35986bf015a0c32003c2c90426002c01d842708da445420e8413083e108c220800716323104632808f09aa135c1d082bf0d66014459c82eb185e02fc02b805905fa31441918ac1158625c41e884290c5e19440af40bfa22a0bac617862518821c0c056c32305fa3142028d11500a2038c5f34079896601e42cf85a121924222028c3a1001200ec23682bf0d7a191407086b50c522c6420980ad02ea2ec40fe85db0c6a167c2d080511eed002601d846d057e1af432280da800f110c22082c90426002c01d842708da10842098423072a0afc35986bd0dd619140a38b17189a030459980bf21ea0dec1c08009000e04340878b8f0a12055c5e38fbb031203840bb80db81b6) (ReplayFast.packedGroup 6 0x31c0a7806c9eef11247bb4fb59e7e08225b4cb690266262a7d9c56d0ace26327d1c1cd08ca09448004d4d833635327cfc12b20713e560e582229ef3146c24b849f04113dde225851a9eeb11cc2ff4cb588ae32d279fc6030c1217f479f4f6d89c60c6a7b3c609012b025c04a81a8875f0ebc4624f47823e094a7a0c24f20893cfe7ce81e882ff16140bf490583622412796c58318b537b64cd8ccd1271338e1b58ff4987f06648124a93828a050c5494ba7835a04ac0b44b17825a100c548c611121529b60cd8ce294a315f484d4627825606b430685671755173606580870c4d05a62e683fb02d237b22f7c5670c2a17ba527c1430b0a06d42b3874101d22c5a48ad0df149d19963098665137a26c461f89b68ccb184c0d689150cca04b4528856d175524565368b6b149923b60a2858318511e7e86e85a88d33059c2b6813305961e7c0bd46938ada04cc1658699174d194e0978a910ca606cc4768925122a173c306904a8ca7056c5d586530c1a1a4c1658ab89523238454e8a910366183486f4c258c1a3092784c12b02622722612c1ad025a15945d546f582861bd461288b1116e0eac2b681310d3a1a4c1654c258dea093c45846f5835a050c2c2812b1852056c4748651049e30920bfc1b102fd199637a818d025a1992773c2930b0644ba770c1cb039207348364dc3a11e419c83e4caf995e07e46e14ed78e76169a736c1b7069210ca72ac1430596093c13586909c370c040824e1389962ec26f9c45508b6146a6f6c17d07ab0f547c54dc78836050c06e4dbb86ce40f26c1c2271ab52eae0a18585175535fe140827f029e07926aac6111945321e308812b190d35360d281029a8705145924ce3834a04025fbc40317ed30fe0da8c3e999b18340d88c64996b117428d4cb382ce3e02651c1b502620ff48964c958256093c0ad906707552dae0da81430c261d04095852516d6056a648cdb70a460da46d44c878802242a639cfb50b4d242e0d68fd50e121c1c32a8f6b1216056a632c4010ace17be2f78fd498b7428c2e787470bc9314624b84ce989b100c81c4c4b80663d1c0284c41850e18c2156c517055930fe0a18585185130ee30685650b49190e0a986430d1930be0de9084985304c42b68baa8c871564142453f8d1a073415a855908c9076e143864303b614fa370c1b50dc12126424816c8deb06d40968fc91f6517ae37a90f68b57072c0e485d082c304c425586130ada05822d3c5ab0bd6169a612c69b075530862b685671475305e2e790a30e8e3e2a2f7c7090e0e1cec39a85a50bde3e2a609cad5181f15b457849d194161d044e84c0b95e21d045434c0187da06841de4bfb8262288a36ec6dd0e992fde2f28be787aa05f25e9d0272135178e2b385e2979b299c3a08a4a84db1a7c1364bc983f607b46594bc5978a2f22302c1b10c092f2670d81ed1ca92f1e7f88fca978b07ec0fa8dc296e32dc4098815c978307fc0f981f91b8d2efe1138e6c97630d9c29c442f836a10bc2b285ef091d1c4e38990e691bb18342b385e90e9a1cec2d2907b0b0a0efc46e4baba1ba16925d3c2870b4a161444d4b838836050c2c28b8296ef2ddc0ae4ba3825604c44db42938c2a10ca135c69b0d4a09ac1138292973314e417e820c972f3f24216493d825624f20e0c1530509056609583d108021c2438386551ed605640c681c0875f10941d74b938c2a159c5c946dd8e761b725c9c4011ef20f424fbc12b026227da5c7cda901ce33f25c3c56d1b692e0e12785cf0c1a41241d54b7fa02204822e9c1b508661c1c7b5812b0dde14240c680e302f510c62e9843096f706d40d988c8909307fc0fc884896df1494193c327109321245b78e2886630cc470e8d4704c237c20a3c055214e051c03b416d830e05b25bbc56716e3183432986590e6a1cfc2f1c5e30bde16925b7c26104c637ca5b5c6590e7e188a5b4c12b05a12d9e0b38b3896af0544076415f9e82057a0c0cf6b03012d2e5a581ff03f6327a5a7c14307552d2e70d81f919c52ce60a1812b16711c460da8710968f185c2194b438c2e10aa424c3271a990ca61948848967306b47f0815a82ff10c438487070d3e3dac137818d02fd27364e6865096673eec1814b139626439a596c0550cd319a48734b25a06a056a590c11f03512c6e8688ed6963300cc02880551e8d2c5e30a8b1582be3cb42d24b138e3a3c844fa4b0582a60a0a560c12b12092a862c2814300e127e617e890093eb125487749cd8d3609ba4c2cd5504be356a345c68b0ce23c5a342c03921aa42b478b41878d0a324c12e8cce830b061c648418384c632d20c0c181030a060a2d1c5670c1e1984331873b0e9e3e2c2f485ef0b4525de01e8f16830f097466641618b561cfc32c815d82c2061c0ae493d835e10041e889050e121c1c07186551ed641a2485c18d02f924261268266920b10041e88f6d0305168e29085a280cf3eec0338234918f232c4638903868e2322480cee71dc2148476f48ff99b207d465548499c26350c1308dec80d701ac0f246f9992a07d4651467980d21be2315c49300ea19e4258416d8d0a3292097c14502862a42087c567127a10ca084c567021d02468218b1080e3159c30680bd083606cc2d2873f0e721964357819721461c540ad815f065a042404885cd025604bc038816d0c55210e3a089cc8f43)))) (q (q (ReplayFast.packedGroup 6 0x5ec30a84970a2218140db80ed069227746328ac881db125c0bb8699050e18140db84970a2205ec30a8177014e01b4219870b02a203b4037893a8c0b125c0bb8605092e05dc34c828702f605dc053806d14a606d438888af15822392076c1b701da238405e80bb12a518161a282210a71125e0bd8177014e01b42fe8605054608840d5820d00de125c1ea88e1069a2452484c61518ca2bba470c615086641d4385819116ad125e4fc8615092d181614388e112122c344708287121205ec03681b70c2a1814491893918ca266a49dcc011f69248e121852112562e4c4ad490982f624241a68a83149e2bba484c741179a090c54148e180da05ec529828716d623e2388c61516fe1c42259c68f005505ee036817b114e25642888653133a0dc649d86110cbe25b20bdc17702f60dc4288865309660a1c34cc2211731198617e85388ca70d2456344b3814e27a40da8ac118150dc60bd80a7036a1094470837083030604383417b80da23ea0bbc4cb02ee17f432982a3033606ac7e980a700da181c259899314e614fc5388ab5140a2c3c0b3812b0ace173c0bd8e550cc22a5c34a8909050114fe1218a62896705dc2fe8653054606ac053853f0d320f5630a8917127225ac4cd81670802173c1ea84b2922f090c1a6892b129e197c4ad469989521a6448ac13913ee04242bb8d908d331854121834d168e174c3848699138514fe0bb86531fa601b429f895891c3090c1a689c1158229e245ec24314a914fe1b8861704860d342e989c082ef132c329806d03d6131405385fd1fa60a8c0d5891502ee264c48e88d3117623ac490812b0c26059c2b385cf02f6437c72a86611226237c34a89091e7105de05385fd1fa60a8c0d589150c2a05dc24bc8bd18ca24920bbc0a70bfa0a8c0d58fd3122a066c0cc8221092e12a4303892305021d5c32681770a4637f477482f50ad62c6a0bbc61511c210cc0bb87090d3223020bbc60302ee333448d891707da14fc7b14923814e17f415181ab1fa629dc48ac9591246247c45f88ef124e2c2430b8ac10a461d42470c6151dcd035e06b868e91af43c463b46998e76159c2d3453f8a2a0b5429f469382460e42329c4cb0ca51996168893b131626744b681af049e31321c0c6110701194e14382fb040612a4053806d0a02235c3498665077e40f41f7865311c224e44b0898912d606bc34c48e18486184c4aa895b129e10642c18c168ca723844fb81090ca523860d982430c2623842c181450b521cfc32c8ba302b51996254821b137204e43328577137e24524dcc9930c0a0d346f648e191c226e2586c34d12f51a4e03682870d26235a53bc6f51ab6294e44b8ccd1151235e05388d719d51d662c2874b02ce173c12787590e7126fe08489f71b06358248ac9bf14a6189c53b48e1825623842b386271229238652b8b6714bd235e4ac80910486270452a8b6714b91a4e37a88a5112e226c44e88a10c261a4a37ac8e10c261bd445788db11ca235c0d684030b4632ca368c1ad02561b42539ca7304862c326adc9211146237c31388ba953b159c54e4ceb92b2238c45f8b6711dd181630a8605036e10cc384873b0c4626664b082431299181630a88970c0a226a4acc99912b2090c453499392ae264c12188a2996b43c460080b702aa3d9a5b5c8d916d622ca648c015004602da141c2a303360a0a600c00f217d238649188bd124a189c4704bd3961a2c442008a069613247c4938401117d1996121866494df2464584824314dd01b6043806c9673180c3038c009533130c27e8538952b272c54c8ba71529092602d8248964310045e94a9d8256173c72a4843890613fa347c60902362c820b1c28104020a12050c0a11f7901b603681630a5a40120bfd05d15e1058e0b1900500d9058e03684db06be3de2036c16300da32420b1cce306d21a3c03685fd037231041b8820906d20d1430481d11f923cfc06380fd0352029c0b1817f152e264c59c8a0482ff18544218961127241e40bf48438c2a210c38881b518ca2a72347c06d0d1e32462fe8c411eae031c7da47a1893a0b6a347c5fd1882338c1af8df304aa3ddc2ba806d01b207ac1048f3f001e013c00d8135064e05b42908c4b0d1338ac2ffcd4f04c237d2036c5fd00da080c31845eb88f6434228dc54f04b5092e065833c80db17f462082fb0bfa182430183ad19c63f9c1748f631be60bd426280d903d615d412a806d04961a2434786250c721ba409c851b084a2bb4198816d065204241ab80551f2200d403b451b82720f1c208837107521e84194810913ee3d346ad4371961a26645038c87162101b66f985fd0c12180c1d6851b04aa15d417d810508be32d41748d4d00da40047b18c3f05ea12a409c812506e217fc1df8ceb0bd627cc2918c911f6638ac12e8ece93e704e419845eb8c2617ac19885231b0a27cc0988c909b0b04ac6484ceb82720cc42918c9105a32da41684c919922353c651c25f1b0917fe6f98255187e04e406c860308223ffc67590110c82184c2ff89c513be27944f58143194517fe198816d065204ac29180551b3a353c23d85fe8bd7160c2f5908899d7394c2918efb1cb23894675847b01fd394e7798ce11c3203fc729501195d241cc198406d818e01b27f3c2fb1fc3032c7ab4fd5892213c27e5c05500663d227e4c0691e7d3ef62728218829f) (q (ReplayFast.packedGroup 6 0x159c1f783050bd21b7478441d983b227aa135c1d904ce06cc04881690e1e270450589cf13b2050c12785cf04d61944168815a83b301b4048851102d21c3c0de80d704ce03b40ec82c50256159c1b38305827215dc5c742c582560d9c09c85770662039c6098cfc81af094c01080d683b3099c0d9809102d21c3c288812b058a0764296903d07de0efc196841b15260c12196ca8b20c22aba182c0dd15510b160958afd153e371c55d4267812205a4387851100da140413388bf115a230445a88af11620a745c14267812205a4387851100da099c0ec84ed0a5a40f41f788dd122a2392133c1ad11aa249c48388e311de0a74061841b0286059c0cbc24f032e1aac84841d983b205a2117cd2901c633520ecce13012105a6048851100da08bc0b48995114624dc4c089570cc206bc20d829d132e24dc30185fd0a02181c4b481670b9e07644af828705463c8c0cc819b0e8e0a047c5875707de0fa432041d98b9e18342c2824f0e361a9c8484169845e27940488169068a2a6419680e7045e2bac076851115d218340d9806d0256159c86f8ad903b20a1c696864d1e7107661d8826d150105a6048822f065a14445758ae90bfa1404303816913de26f43e787cd053a159c0ec89cb050e0a8c0cd82810eae01c44fe83bd05ca15dc77140718b06051403841d98a2227bc3e687cf0a022a820b4c091045e0cb457585110cc22ba430681b30bfa140430381690256159c86f81d9050e0a8c0cd8281049a1d5c13386970d221abc352832f21220b143468ab283b30244117832d15d614443308ae90c1a06cc0b4812b0ace437c287850d0c4e2a54547830503b21b6c36c86551ed61b44071815c860b206440d8385027215dc2328da9098613f42d041698c1a06cc2fe86030256159c86f816915ea2bdc3138a89050e0a8c79c8199049a1d5c1828aac865b08bc036891f124222ec306812b0ace06b40b490df1232244c19688d311bd0cb60d6812b0bfa180c14382a31e72066412687570d3e0c1681c83ef07d108be0488511045e0a4c182832d07aa0d244b843d58a2233344988567017a18442808e6d0e121c1439d86d7033e1d2c19789330b0a0b14496828706e31a343ab8f38865b0244288865306e10c1614980910a2214744ce895b1306181414e80bb0c2a1ebc3d885fd03d6180c28086071cda135438283050d4a0cb44b28287054606640cd896f050209343ab8f5507da2642196c6151cda1c1436b832f0e121cec26a84150b0a188c38a85a50922135c2b1856b0e250a4e036889e845f024428881b5065a0f5430a85d3045e0d2463289dc845f18540da85fd0122144407686030a02181c14987090e0a1c1c39d86870dae1cd46668567149e41ec11780bd09aa0cbc18282c5085e0a1c1518199033617bc14083ef07e61d5c1f5868d13f510be21789c8845f159c83d85010c0e26d44e389ed01760a1c58281d1045e178c1078fc48ba70f5430a832d036a17f404885110c06140430386050526174c38289f10d4a135418289d1050e0a8c0cc819b13b60a0412687571eaa0fb4501460586922b222e9c3d50c2a174c19643d5865a02442888af10ca624f44f4432d80da0cb447e8ccd11650cb603688bf124e2c240958a9083b31404197832d058a0c1459c40db80b60762048c06d0c0617f43038091050e0a8c7e981ab0332066c140824d0eae181406d8959132618541ea891701ce24e44b5865f1335036e06d869d0daa090c50489d7140a159c2e7904f07de0fcc1f48a008dab26f44e185ef07de0fcc1f489ba8d3b417c50340db8d3a036c0958909156a2c3c81c816907de0fa453740db848604ac36a8a7514b6159c06d90908dab184c1a685d28d3b29cc095869d156e2294588469d8486185c1a68a5d0cbe29e2302c60512b2225c44e88a91326159c2e78401209d181636a86050d3a2494666891c8dab22fc46088bb0bde0fbc1f983e911711a76302861302561a741f783e90daa24840b489188dab321c1fa891a8d3f23c466688ea8d3b242c490903911d51816477892716123e7a2d1c4031fd5024603685010dea02442d1899905361614302893912d6266c12785cf0c1a248a302c2430c09168e34e8a830366090c4d88a4914ae059c52684030b463e0234ec5010536161436a88bd1412275c306824f0b9e2d3c34e869f0d4e1c5c0c78294917b09b455c8c25156109b6095814304d91b560a185850366184c12186d5185226da36ac2430c4e050c52f812b04db093c0b380dd169e17c436a869c8123256404888bd153502461368243012122965e9903884db050c52e89c114f2093c095909101ba1aa42fa826c8deb140447086f5114a226c44b889d1152184c14d8585049e173c491d0910d521a9c34f871b03260eaa469c92111d622ec54e88d28deb1bd44704915835a050c64a88f091c3256447188bf11de249c0d6812b049e3134487475994a20a5a06bc2530036035a330c0bd017629aa0bbc043016d03b60bb80ed0eb20884330475982ee0834143817700da24ea3a8c4ed0ea11c46106827704111a6677a84351df91816495895b129e1d644a6453f8e721d2a076c06d02ee03b434c8c010a7e1814573453f980214fc302cfd3037a0a1c302469980da03b447b8fd3050e06f40bb8c010c0b3cfc1048043077e32d224bc1ad20c505ee26d84fe81db) (ReplayFast.packedGroup 6 0x1144227841b082e011408c802b01160c2c624809b014a2d8c5ec81cf03d6022248cc41b0832013c03182cd186d245e46a8263171a119c020891311d63182489c39b122d23564898bb6880b0364202804f00c6106c20c841511ba0d443718625059a2e92202c0d9089a106c20c841512320e9c1cd840511ba0d4437186e50c4a1ad47be8001059a2e945b28f9b175d101606c84670836105420288d50579246606c84671215245e15f8f8d122b105c20c854306f510160208405122711f45dd490b883610541a885490571101601f803b08a2113c2098b61171a03dc0798f2520010c1e20b84190a860e5c202830706f5101620b84150bbe0e5c20248bd813600aa160c41708320e6c2a188bd0581241e1318b7911d704641d948d38bbe101245ecf8d06f522ee07288ba85c322f417043098836105c268830885c30b844758c70917b0b8463886e30c4a242461c88d305be308a170c907168a106c20a82e10d861b9c45e835085c3241c5a288d31846106c20c82e0920f234c611890705f231c2483c9070dc618944698c2312120b8c61c49098836106485e490791d60c0463848eb882a106c47548f1811e0c2a470cf8d0217105c20c810b06f91bf635f86fc85c30b8447048eb869e14945f848e3823200aa470cc3911bf015416648dd883610540d388d58a920d42469cbf1177a11ec20d8415034e152c35a86e506a2091486848c186ae1b9c339454b883610542a548bd81d22fc245dc02f00ed22e601980b701b23d2245ac67700a1017e0e2805e916306e42e648ad89f6400a452c1b300e63cba44ac5130d5521ee78a81e881a3187c28980d10b811386270826304be35ea35bcd0704be348a270cd4104c237aa123c55304a9071e1308dd681a336ec289861f086a14ec17a81c71fa6144c20e861f08a61374270860b046e08e4265827901a1071e2658fd30a26187c6dd84350a763c6c11081c70602171435b8247213e107425d813910f211942a987cf10f615bc2b38fad02d921ee43d8911131a228c51d487b84ce10bc198856d01d2249a43cc87910f615b444a48798ade159c43c40d181a2079a451c07302d91f3e2aa85510c151f362c8860b0aaa0ef23d8c3a10736387a3d7c3a1074e352a3abcad50ace2b4a35bcfd30a26107430f842b0d6e16ec85446b78c3e1074289842b1fa6395c2de8f82848f187c12385130b830d9c29e454b834e15241a742478a96144c7e98225083a187c28e83670602132c17a84bb207a14ec2e081390442087411b823901a2079c83f82790c16103c1ec82471c3a383c6a88d0b1c42039c1ce88f4848f091c345cd9f04ba3b0a123c47b02da00cc0fc868b048d15f60d681af113d0a5e30685cf052e15f42f2454b8c3e40247e98513084a187c28e83670a7a0884879830105ea348475a8cc71d32130c072873706b2152637386b68857152c2a4860a845b18441fe856f0b9e413421540c3818608b23a5cfe50c3a0db481681c68e8f142c0e9873c8e2f162c2c484648e27086c7f246ff8996405237cc1bb1f111bd630d86308db7185c36d46dd85aa41c236dc1b7069a10ca36cccf104c2340a137c1d304dd0e261c483ec838f03240e344a18942182a36acc21147215bc52346d183da391a11ec1c904791abe32f8e931d760e9c6b846979d0a1a5c6ec43f787ee159478746ad8c0617e429d46ab89921a9e30c853c8b6711f422984dd0b66133a351c1f9088d19a602a852108d207fc334469f890a13fa118c2310d2515ae23d856a852b13b414a46438b32190a223c475088d1a762cc8b0480d71294035469783e238ba070c0e105791a5618085388ccb07c471d431789c60c5a329cbc50ca50ec61d886648d2701842934691880a05ce37f86b68147028c1f181728cd70e7c69746659e220e746da43b187360e9c1d881f11b5919861d883f587ea35421d8c39b074e3522133c3b104ce3ada302c6051451197e32f8d770742359a32fc3a507463a62329cde11d6207c471a464186d604122eec0c901f9127e24f81e280bf136402f83ce865f177419746098d1a0f1a302ca27068e28822fbc1b5172d17a604990c68bc737546e7839b1ba517765e08bc90df1174e23b8e288b4b171418145a19b1236441cd8d8c89ab168464d84d519b116862d08dbd03ee37ea2d0c1fd03de391a2b5c47308da389a2b1c46f08ea11ec77f4527893e079226bcec1074e35d226ac1f11955130e7a9847908f63a62259c4b3074e0e7477244b39db20e7c76a442f885e322c646839b192510be21783a7073a339a217ccdf073e33721fac39d1c410fce0248f1e865f0f54661832f192d0f561ea866b1b710f560fe81ef1c710ec675b839f074e3a42197c1fd03e2329a186c6cb06190cb676f8e4503ee3352182c5151eb2092a168c1cd09650b2e2ac8692858b00f4645429588e63c02149c3f5159909ae6d5839b1b35099e79d8d6e8493185c29341d98b9e059c5f385e6833f1254124418d8d2a0b2a0b4c585021f185408740a18c2a17740cf409d8c12139410c80a1013a06a2076c2990b0a093c2fb86a30d5a035e1d5818d052902462b283fd209d01b6048851101da01b40b481d904ce0d9c38781bd01ae15dc09c826b1f660cc418280e71a4a0974685426b8cca258a133c29303b305a404880ed0e1e099c13581d90c1a384c1b384ed207a))) (q (ReplayFast.packedGroup 6 0xb8409f8417082a0efc1e18b0103ab15b4585413f877e0b8409f83d7032a0e9c1cd81391709065620a8ace827f0efc09f4147802a009c09b41078022041a09fc2e1032a04fc170804f00060f5c1858211028e0acc18a81d484233f5c17a8c61073e2e320eac2d50786000c02782e10836105c20c8345183a305460483010a860e7c5958b7500aa0b3436486c50c7618b41c1811117ea07341a783bd034a05341a0804918a22d4c0f588ba827f0c2c0a38003009e0b841a283c3032a0f5c15985ed0832105416a868d20e20f4c0d283bd0b2216547d58465002a06fc44787630f4a201c40c82c30ad2158409f8bd1181220c40ea8f4d04224392185c3d7077e0c2a1a7c4990b221192185c3c308361054579800305c2062c0c985ed16060b544c3868d151a188c39f87390cb21a6c0ad82610755051e0a3831305c2065620d841515860f0455e8ac90aca2b1a0a3c3bf082e1054570411989e22f72001c2e1000611ac25640a58096026c05b402d8836105c0ca4003800600b405240bf855a0cec1a0809b01a600aa023c4df08c900b6170902b0a0600b405f8b48805b0b7c0278047083610540168b23174a039448483510dce1b0a016c503009e011c7e8802d05be046413182e08233106458f8b6516f207f40728146817f098c5a640a58006013c7898047177619ec5b180e51681000e170846b082e106405f8003014a00ec2f08913057a312463186b302321894634890907ae30dc1da8ad6814b02fc00182e108d602941cd8913122a00d43768b410d8224241758c36814b2d8c63180a5074e0fcc5c8411988d60fbc1d0854b0571000e170800306ae137c1858041007611ac20d8415173a2d34292834f0dca1ad415c8119073642ec5d7430b85c211ac20d8415057a1acc35a86250dca24241a8834f0a4a08845a88bdf01ca0bac593400388d6106c20a8649043e000c15e86b30d6a1afc3728311069e14945e740038836105c20a800300820c2c5ce86cd0a4a1b941a7464988d6178420d84170dc60af439b800306161b3432486c112111b8e20d84150d6a1b941a7852516a1178601d85e100c50d5e235822116b200ec1ab85498a920af21abc35717c119265aa82eb163902fe05f8c1e86af106c20a852501ce0d5a05fc22116a62f7405f8ba08623106c20b809309b20c42240c3090dfa073a027c04f05c21924240467b88320bdc16f8b41186e00cc0fe81468c931214324851f0a4a2fba324c48508ce106c20a834f0dc6189448484ad05be30da256c41b082a147c1a786e50dd21c9c39084f3087a11042b384ac8903013c240848518de0d1429c8bed082a148c20c8adb077e2b9a05fc41b082a149405f80e71181013e02782e1089a2e84131825f16ea44a45fa45e78ade19ea202c04916e903ae02c8908814b105446a83bf159d013e1708467009e029407585e7007e10141d082b90d66152c3758914880b11342338c691712101437186e50c4a1ad448482b918620e6c7cd8c5c8bcf03ac2338913057a152e35986b50c4a1b94484840518d2318c61b83a1076a2352202c41b082a147c1a740eb88ce04643598625121203aa08cc1a705720e845d940eb81d62e942a5852517bd03ae233864901d604643d885e7175d0466020854b122614945f240eb88ce113420d8415080a0ed439b86b50dca0d4407488d502320e8407548d588322b2a324c4670836105401d8913057a1ad4372835101ca039c5f28405876a10641758acb07422cea052c04f05c2113423380a5080a00ec48982bd0d66189435f890900c62ebc5d28ba907ae0ed41c5440585c2119c202839b0bcf245431684898d720ae2202c2e1009e02945a6844d0896119c20d8417175e42ec5d48119174a24240cac6c30c4a1b3c359830b00060af208cc4191f360ed45b283a71595029602784a905c2122405283ef11ba152c29280eb88ce010415e86bd0cee13b42f8818b032a17b420c841500a203ac32487350bce2bac1df8ade814b119c0208913089a0af446e86b301ce1afc0318be104c62f9487c8b6c80c7106c20b88f0809f0b84226804f00c611f446a86b3080a1afc0528b4116460c2402082c116622cdc1eb8fa904c62c7a052c6b50dca1acc35f844b08ce106c20a803512260464184835101ca03a40528b4d175e42ec5d440a58272029246ac4670e6e2d0459180411ef9101635c8701080a2d0459d88d38742073a202c6b30c4a1134233841b083200d4489840507420e9c62e8b891f36237c61844058d721c042338119039e242c0748be88233235446e80e917dd018e2338b3f00c6319c1d0890b01d22fb2031c467006a244c630844d01163ea45c683a700c5022e20d841707ae311c39b86b30d7e0c241858c6f011e024c5b0821f17ad013e170808b09da013c2444063882e106420a8aff077e2c02027c08b089a119c20d8419080a013c03188d305721acc35c86250d7e1bac38082cd061224540e78c2d184e30c487c811891a71014031804f0116106c20c83a70736234c3598625059a2e944838c2c91a7069c7be8b65175e00ec1f98b4c880b101408c8045098a022208cc08b0836105408c8b651e6a1ad4372834f0a462e720e7c417082a234a08cc08b0a96148c052c26316d9022e202846711aa010448981a70d661af435f86770c4a245c23e8c631232022c1318b908117) (q (ReplayFast.packedGroup 6 0xb9c29c453f827235c229ac36b0c32131c7e641c18b32070228bce7904ba35da1bac3751c1d13c61eb82ca899f0b541af8210805f093c82a90872089001e01780068667139c1ed831c813f027c19983188967079c7c78065047112b60a1865b169d127e225845b0af511e60fe8b1888d70e84222442188424072215c5230eb1109e22684fe88470114471441392f2101688e897087c73e2c76b874c87b309846f443d38c3e18c21e0c49f1f1e14f21ddc44908aa15ea1d5c1ef19750e2e1ec838a873f12cc2d043858eae15bc60743778f321e5c0154337866e3e521bac4e10d150d6623685d2869f11f41a784fe86a715241ac434f88a6112c267430d86460c3219cc45908a2133a19bc45f08a213fa18fc45d089e13fa11ec1cb04790c5630e85130c150bb62c7828082eb3edc29b407788ea3d0c223400b93be2b542008ace800300045da400781c619a2000c00b084e11bc18a8001000e31542928bea800f002c18a8427000e05d460d841d08460bcc1b78b3d01b20cdc625400b82ea0bd460d400782ea306c003846f05ea109a003c51d02ea306c1768001084e0bc462a8007167a00cc19b8f170cea18e403b80e917d5001e0ba8c1b0a3a0bb41c28001800e05d460d8c07188a002c258871d0e46189433b8f1700a2000459e82e318661c0c19182ef18a90bb618a817518360be41a78b3c82eb05d459e847b069e43420bac47b008205d418a900e82eb0bfc1768c3308f6010462a831f01b22fac19c8c4506460af486886b503d607b43728c0317960d4c030849b0a3a41fc7ad81748673301c003431f8846001c20f831f1ee2311218fcc5505da30cc003804308f6010419182bd21a21acc0f5862517722f2c0308088800f2d7c01c8007062a0ce459e82ff18aa0e7c60d847b06ea0afc35e864506ee02bc86a808f17aa0c7c622439f86722cf400382f906290dde0738bea800f2d7c19c8b3d06ee306c00390a504c631b21c2c2f9084d001e17c800686ef0ce459e8b5f007211ec78b86750d7611141bac37518da445c62f839d0602001a1bac3a707360dd45c5434f83f22faa19ccb5f00722fac0fc80e30672311404780af066e18da19cc41f08460c7c5ea868508ea444463543378842108c029805506ed0c3618681a6862b109c0fd8bea860f0c1c6c3839b1b010c1e1d3839d1d950b8624290b4855b252409589aa81af093c2c285cf01ae14fa0c9c61f0a6d035e34d86a501ad06361279091026606343544171880206c4827415b826206d40ad413f9f6e14f2001c13f0326000c1e083aa80bb05c402e41d5808622f20c9c00308361054561404fa0761792001c04f000616dc2bb404f8326013c0ca4193877e2354027c04f0b3a04fe2bb8002809f106409f8415009e2b6209fc04f08320f1456e404f809e04fc1df8417082a0f0c585413f809e0efc2fa84170316064c2f684151852263a027c3bf03aa0d1409f82ad009e0cec18982b30b2a163420980030856032c20a8f8305c2214c23242e1800615742fa818b032617b420a8345090e11fc29a8303201a01bc58a8978809f18041dd804e855b069420983450c160b541de83e1067507561e18607027e069419c83bd0006153415a80cb077e144428a8517000617d40c581930bda10541a2900d0aba214c1568978827f000c2ae85f50316064c2f68415068a075409f83bf07860b5419e82b30626214c4bc8ae905c21534156c2ad08c90b863468a81175604b44f242d9880640cc2d142ad890e11fc181806f1629075628b82d9068104fe2fa84170316064c2f68415077e0f0c4c78c291615011e1598483008d022e263853c80bb05bc015404f83460cdc1f6400385c2105c20c8415060e04fc0018b0707860752001c05d00060b841a28315009e0d3c19d833d0c06068c1f6404f862a01741a2808b06760c5415a8307009e10541ab838510a60ab2045c13f00060b8417482df05d6307459f84770742022c63343578832105456c435586760cf4301872a862b0c1c170813f0832105420d8af5078615b457c413f860e0174027834511aa106c20b841515e621d4580887705aa04fc59c838505590c1e1e283bf05c2106456e8adf0aca2b2a09fc33b0cfe0ed416c81a307da02fe2ea85d708c901761ab83bf027e000c170841500ba319c05f8c1d07422b3a05fc13f00060174633804f05c210545678fd1074a01345c6405d85ea013c1598357082a04fc1708345060e02fc1aa841b082a2b0c20b8ae1062a214c1ab813f0566013c1708413068a0ed41c383e3070a2b3c156839f07420d045c48b5d033a032c7bd805d167502fe20d84151586105c570885307a60ed41c38385159e02fc1cf83a100922e221e9c41506ab2b3c1cd83a118b90c1e1ab813f0566013c170834518320d545a983d3182a08841838c1e87a7106c20a8ac3082e2b8442983b5070e0e1456780bf073e10121aac2e1027e105460c8355183e177c57543558836105456182e1043a2e845ee8fd917a211e401c80e714c64354342863f04821b941aa43578832105456c813f00060b8420c83c511aa2b744ba8357074a0e7c17a8c668757106420a841b078a2bd21cfc3a7074a30621abc5f50316064c2f6879e8423032c1a0413f827e0844170434f85be0bac1748b3f183a3184185c035058711dc489421188322b2c2b78ade827f) (ReplayFast.packedGroup 6 0x179405e88810f4e05240d990208bcb06dc02785e51006198c3cd80bb0c9641f22f2c04f036e3d7432386870e8e20022e4c091078a0fdc3f3843706860abc158881f0b92205c40d8791098e05140db907d0606195c1a2835d02a23d7440945c9847e18ba2b9c0910b8a0cba21bc06f0fce15cc21b88588ae700a400f8025002e0ddc039877687630abc15a82671ab217d40fa83b08a0304ec0b6443781220abc158872087ef0f0c04843df899a082a1a1c09108c200a412c84b885b30eac71742c78d7e17a214bc3c5012302444144137869a1dda048c7c308c2113c2b9885d00520abc00b82b50122103c4308851108e04dc1fb40918122173c430409181220ac415982b507be0a5c2bf86010c0e0fb41f281a307de0b641a184350796140442e8861108e210442c860d0aca106c1638c5a87bf0acc15a85f9086e0f9214bc29910ba0ac415982b507be411c1f683ef0c060b6434b8861108e2104306856508360a5c2f2820f0e6a3fa4400850b0f2a1c6c34687968a03088429d42d982ce2174014801f004a005c43088470eee18342b281af05b20dda1efc09108c2113c2b9885d004a005c0cc8501016e0f7c21c8861108e1ddc201856505fa1d321efc2b1056a06841de841f07bd140615882b503420ef420f85c907bf0fbc1ef860b0a021e5642e8861108e2134306856508323cb22e4c1991fc602463ca85c910ba215442381b1012221823ccc3f1108d1e5e2c288108f2b0acc15a841107c91e266d4839b1b2d1bbe0da86ee8d2f0ac415986968e9f1d3c3b347599a7a357412f8d608eaf074406146638f36051443240bd817a02ec331474f80be1e6a393cdd90bd639ea34bc0cb0685086610c82228cc721a439388088cbb00a400f8025002e0dda317c04f0ff916360fc81ed19510fd62c7827e87070c8c31b86cb21f90cae20c841707050c7e23d8f16858f141c28288010e4e2102152c47309e63cdc39b40db892a036a13cc5690d2d017e15882b306be092a027c04f0372007c22b805f210a3d7c0f390770ba1017e00b8029026a118412c87270562017c43687d710721eb414c8167035a04ac1528821049e050c13c8d7c854b1c9c4368461089e15d415882b50d1a22140a2832904f3106c230844f0aea0acc43c8da306562c9202fc461089e15d400b8029026a0abc15882b510f2017c3e4878904f23adc098868d03b60f1c3db80d11aa207e40b087d280bf21e4230844f0aea0ac415a805f107a20b43ca860d026606b486f87590d1a20ba02fc4610052096402f82a50f2e1eca152c167035a04ac6c3824f102a20942e7860d0e55017e0b3829908c200a412c8727044a0ac415982b50d1a0ca402f81ad0256368c5ca82a510de221c1958d42854b04ac0d681670b9e183439590df10e1017e157837505620ca4230844f08ba0a9422b82b3056a1ecc3cd8973061e100c099830707ea0b1c14b8daf1b46151c23d805e84f31efc3ed80d70f75065e2b38f92809f013c3e14189843a3f6a0bec1b300e606220a0c27903cd013e18f877707de1c9c2308029002e0ac415a81af009e065c12c81350eae1e64409880d083602f4095829902ce173c0be865d0cc618bc3a78141028a3e2c40b88210b1a0ef23ccc461005209640d78727089e0ac415a868d03b612e47d385750f3201cc3f487df0fe2106c05e829902ce04ac6a14799802e00a409a846104b205b23abc461089e20940ed84b91f4e1fec2ba88a2832f013c3bb872700521184134825b032e21bc41e841b0ead065e41481af07de418a027c7770e4e013c05e879a809f1ddc1f781970f22076c7d3879502ce1ecc2e781af08c200a4227801704b204d425c87ad0aea18342b3816d009e038c28b8de8832f1c9c3cc819702ce1e523ccc41b0f35065e14d81af0f661e540cb8461089e117422b82b1056a05040a4830f077a163406b87ac863f0c7c3bb479781ae1e423acc80d0f2a20e4313883c8d9b184c25588a48d6f1adc69c431f8eb213b439388410f860c7c43080d1105221542e783490d991d6639388410f861d6442c834b08c2113c414886120b221541e281390aea1234423475981a2187c7a28855068a20a482c88608eaf093c3ed8029002e1ecc09a8143025603746b1474d9a7233b40718eba8e5704cc2b78bf68e4f146415882b301aa0d0a390c36b098e0c0a381c51106751bae15882b50286051437546fd81aa3ca2375c8150d1a21c225cc2890b1e0a040cd8f5e82eb112422a84b902e91ba678c823a8dcf100c4f246e383723d7a368c7cf07211b3620081b11f0d13a627482188bab288c516848d1345138627081ed0ba9138668781fb19fd0dd627083748d8b136c26e860a8d53050c83e468b927e090c44c46858892438233fc47b214119ee4fb8133127108de11d8f6d046d196e22590d88ad728cc1a48a3c82bf161c0a2815f1ff908de27a82368ac7158c2b58e0d08d2382a324c34d20b118fe073804e8c772fec4a14639849e35e231bc03b057918b65148a0f048623120b2c03b02c9188e30c813e8beb17d46df81f51c1517d60fd81ed1c95175e2eb81fb03da39422ebce1503ea37022eac1f51a11174e01f82bc8b47032c062831a8b4300ec2c8c46d092615c22b4c5691b7a07d46fd456983f61b421a9c03b01ce0d4a2b0c51300d9152e2fd86070a79152630f8fcc8a87))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7a21dc4b7087612d224ec49d0941163624a805b044e0b4c79389f4802f005c3114175802e05d2211c0170845075600b81d4817f005c05f405d802e017209fc017027d161e00b87168ae7005c45642d1802e0b422aac0171f450de600b8378895b005c849446b802e4002232c0171f6d118600b8f1c829b005c0a6402b802e00aa22ec01708c9113e36c8d0a8867009c00a8433089e115e09d8d3e889f0fdc0e6844f03e239d412f8ebe889f0fdc0e481cd1c5a10de12f8e3c8867049c1fb81cd07be0c9c0f8843187b2375a1fbc1c904f20f9623184510b7a15d21efc1cd03920f7c6e4825d1c7d0f7e0e681c904c61cb21eac1cd0392261469d43cd8c0614f211ec1b104790e0e2398382875707b41d543b1847e1d1a18fc041063d0e2e2aa838a871311dc235435988f60d6218ac41d062905be0b783888007000c5c0439f80062f8a1bbc00318210dce0018b3486ab000c62b43438006314a187c00317f10c160018bac859f000c5ad42b580063162159c00318790ac60018c4e8537000c6154299802e089405c8fb8852306c4218423d8c222c820acc1b102b108ee1828210846f2f041ea40679fb2019a0b5c1670e550526308843281731ffc0e481cb0ba202e2076c4ab0a5103562fe819d054502e605c87ff01aa052411d836e81731ffc05c82370b5605ac076834904761e0a11bc0b9046e08f43ee87b520b21fe211ec7ff0396072411a819d210a118c0e6802708a2005409a8575066103b606a81c903961d7443540b982921ffc06a8867046e1fd411d888b0a0a106c0e681c9039616ac84f82350efe05ac30380b9033a3b8440c8831053642143d2888f0366184c076824f1cca0a44256423b8392072c3ae42378ffe07240e5875d0ffe03542d5823b046e05ac3c1834910d508de0e687ff213e072c0e486071dc216ac0f580151f863d9411b82450ee61dbc127858d1be108de0e68783106a207411b87a884771ffc2d581eb029207240e5801511161dfc122816b1f863d9211bc24f00e6332a0b5c1490ffe035411b816b0efd08de0a487ff01aa0d341a5886682d70d1c3bc40d581aa146411e41498ffe072401182370ffe427c0e481cb046a06740d186030bfa0ac43ff85ab213e072411d81cb046a02e43038ee10346180c1f7883f0f82209c3ba880f0836059c0d78149077e212a0a4c827053221142318027075205247cb866707da1bec0b5884e8563118c01381c908720fac1df82fb05fa0e440a3832f04121fcc3f587ef0f160b3c3da42af9aea379c12e8e76852f14647b6414595d22b1c1a38aec827b16bc2db860a826f026c7fd410d80aa12540f9810c817b11ec2368de481233ad46b682631bc1017e1ae84c70a221a9a027c35d0a7900a620883e6804b11f427f401f88ee0afa00bc04f012200a400b83f7003e0fbc1e2813b0cba017c4408871004a04c405e405f8cba005c048802902760f1415a804f055e0ac40a2805f106621dc0988137073e1714181806f02ba1944144869b1e82206a09bc461089e15ea05ec091055e0ad46d28d8b0b7a1e2202fc65d07ee007c1f7804f017a009402f8fc71685017e00b83f7003e00a409d83ef009e0abc158802520fa408c02780910b72171484c4025817a0ac41598347069a1d3c02f80250ef6092c431405f90ca017c3be4025817a185c0da8145026244b200fc3f7003e013c15a82b307ca17e4823819908720ac41aa80bd08c200a42278017027a15ec0128137068e218c3e3848d10dd04de230844f0af6005c014813d10ee224c24687d0804b1184227857b002e00a409e82590661007e027809108c200a4227845d08ae005c00f83c5027604dc012888110e20c3c43e83f10262369a09bc0bd026e2152012c0170052024409d83c5009e0abc158802510ee1e744398799052e3b7403785a4804b02f4012837311121e8c30b83cc804b0abc15a8eef1e0e0e8c6d2401f8562013c0488029055e005c15a813b108e007c18185b90b8a0e7a00fc04f05620acc1258091078a01bc05e8029003e009400b885506ee21041a38296809f02441e28855068a0ec403782fb07ee013c1a18e49065e02f430b878d0fe21fb41e6c1450dc10d0e048801f08ae0a341a181e907bd0ec61a2809100520abc00b82b505fa04ec14b879d085e16f46688cd7073a322214bc0bd0c2e404c28481310dd509be14684c9040d079e30c8e56817b024405e84cd0686007c22b804f03d2057e1468206817b0d0c04884370fce02f42b9815f04de207a0afc0910c32007c22b81e70052005c15882b307ee131c2c383cd09f20dac14b86310b7a04ec2eb8653076220543ce887110c606d4191815e8b0f0244263801f08ae079c7d3832e8ae702f43f38437003e0d0c22b81e70ae60fdc02782970b0e1dc43be876d0ece05240e98dc28b0f02442638619003e115c0f3846100520abc00b82b105660ad41e6863106d6096c2de86530276099c40a880510c60ca40e983231c650a5e14b87811036024430c8029055e005c15a8631078a20242de81d310ee04ec6ac45738686161c40f426f87ee0f1413740bd81b23e9c3f38437003e0d0c22b81e7012217242f284c7017a15cc47f45e58b92161e04883c507ee1f9c21b826f910622343d58587029241f4027865110161a6c13740bd81220f141fb82af0562131c181834506ba) (q (ReplayFast.packedGroup 6 0xb6616c83ab03f232aa355c6ab196207b4650474f80d60c0a165c2cb02c60e423a6c461005606a408f828482df00ac883816e8e8f10cc3f5473584c63afa396ce371d5e397c75380931d391cae30c854b002e120c2e342b9944e268c1ff8a2284a3094425640ad88da02b415c4721807e33c238dcf9707d90de6289869285a30b44015811d06f11c5e51589431426048451346fb8e9232f2378c041092607c42b8451783ee145a26cc1b9178d024e26c809306461bc4058405380a607bc7ba445d88ba164c1498d7e8dd7116c24cc4990b350c3626c830c8dc325fc4b380d712b91b6623684691d2d1b5e01f8d3e8bf7021c320428185021b442fd86071e351b462c982808d8b0dac70d46ab83f207cc6e246a780fa3fe2350cd590b2a2efa2d4c6130b511a6e098813312550a5623b847b052a38aa31ac32906ea18d40b646979f7e171c2c781e88d07092c30245ff803217fa2fcc35906e90f362fc83cc8b930a342e4467d850e0832333c3c5051d198e13783388cbb03ec07a81a88caf149407488ca8b0f144c11280b90c32161c11b465193461d6c50c464f84ba098c733464b874609aa2cac26b074e3c3a183c90d06ea381c135825d060d1086210859508b9191e488890f11b6035c474463d889e349412e8cfc8b8318742e0462f9fd217f43184623873a0e9c69b460b823a3e5a2cbccf719fa0e6c67d45938b2e164c22e460189ce08da2ffc02102a9170e4fb867b12e516d62da85c3046d17be0ff85708bcb00d42368b2c8b93161c2e345b785f60412251c45b0b360fda0a0c4a3028109ee149827b07ee1172205c3b9005300a420545b39a7a37541308dcc8b5f0ba483845ad876a3eea2c5cfd906dd1626248857188da15c22bdc227162515b6236902f0c6d154e0dc81008aa309c4861451780a6124c87542c788da43a419182c70e39127613781e88863127421845018a0204c409988968a03228409588b6897b17ec303853a893b098c28b42db8c3e0b6a22fc10107960494256445783f217aa1b2c3651e5510de30c84c91cad107e3838f6b20c90e5e20f81f903f633ba034c06900ca06a2091c1230ab21c921cac04507f509ae13583951b5e0e846cc4395872a0e5c6cf426b84d636ca0b8c5cf02e1107e6f48ebf03fa331a00ec31b0632139c1f440018002007220ec001093904f6000813c848f000412343fb80021a821fbc0010d890fc600086d0875b00043e64095800202521c0c0010f9d0ce6000887a866f00042d942db80020eb2149c0010aa50476000811c84ff0004814426f80023e7212dc0011e6108de000860a835300040d4416388aa154414281631fe108ae1a68a30842b125433640bb8ce218a487340018176443c00041c1840632620dfc271051d04ee134825a814306d4050413582522bac57083fb13c902ee20f80bb025304a41ff82928253278c1f889de81df22d439140bb883a279420e8ae5159d02ae2c585890c0e15cc84e408b9532119409f853b097a15ca027c5ff04c6328a00ec61f0f9d005608b8c76801b08540df800d01561444027801d002a0d7429d8089026a04a404580bb0ed6039411080ee817702ec0e68027002a07bc09d4135803a00540df8089001a02ac1ae804f039a009c0e481c1026a0cc4074876b0eca1da40f981f9025634ea10ac61f0155070602781cd004e005428041bf8156003430f815f8a220d74803413b9bd2375c130845682530734078ce731d6a097c6f040ef839a340468a825f1a4102ee0e681c90251022e0e6813a809f02e423184510116013c05d8243047e03c43fb40bb8172118c2288783048203c43b5408b8116013e30f800d0a22013c26380ee8117057c04580b908c6073422881c90aea1f8c1fb83e509520fd40df881d0ede208c28380bb0c1e14a4399864f02fa1e3a0afc46308a203c62ba81c9099a057a045c46308a2022c1e2857881170d14006808b01e2144435580ee81e3215c3ba834d10a5022e0e681c9011603c41fb83390b7616b413f81bf103a1dbc1a68818837f02e40e4863c81e31fdc3b5834d0fe9022e1a2800d0a2203bc30c808a81df118c2288574801b00343ba80f101dd04ee64b905b197104a671684371b7103c641f845f00460c6c23181cd004e00742288459002a0f141df88450276216c2bc82db0ada0ca419181cd1b463b1c12e8e1681df20fc1a48852801b003428e80ab99220cda054cd771ac6097c69f400d8af6215c07881c110a602e405d81b70f7a20ac41d850b08020f441c087050e0e1a1c36b8f6b203604a40df87dd047e03bc06180a9015600320dfc1c904de17bc41b400d8ec202e40df81c900b6003433e8683042a08ac11f87dd01b609bc41b87410f2507063b980f18af616dc0e08857004600542e485af01e2054438587c107a2217a078c1b7017202ec07882370bca180211bc06f039208dc2988f648b9315ec42941c190ae15ec05c829d039a06fc0e485c9047e18042f288670ec61fd4285826f111e1e9444880d700e220640e0887e8c0302e414e81cd037e07243e2875f0f6a142c13787d90faa1e1c06b80710f7207043e545e5a0b2217a2e4c57b0b6f1da43bf90590f0915ee2bd88568b5f02dc7ca457b88c611442bd81cd028e0d9c19840d381a600aa0b5c5cf02d516961a58902896f100c57544b58c0e17f42e344a1809a) (ReplayFast.packedGroup 6 0x14542a980c500fa0bac21984230c1119ee28a82eb0496005c30282eb049605142bb824b0b1e12ac56281091f25175e6ef82631ad5145617b82eb002e175c26083830a2a0f141df80790b2a15dc133838f0d42147c1c2867b1aed1456009850d05d6005c2fa8557067641c428a82188beb0bdc2fa43839d2a347c7548e9f07063af22ebc2eb05ee14ec2eb86e100f20f1417b82eb0aee1ba419d90710d260874389c3c10de317ac1b546e98daa3e4c6bb8945026228ba370c0170bd1175e00982f7002e175c1e285f5878616f41d986e08baf01e400b8577070a3afc6bb85c30b5612ac5b443599da63b7c6fc81fb0bd505962fa85d709c20d6404781650c6d1b862d282670d8b0e3c054458f8d8a379224fc49f108502be06c80ae813b0cf419d9071033a069404e43ff8c36163c1ff46df82f60cea368cd6d04c63ad2058cd691ad602c46a946c58e6a35ca218c89f12f60d344bc40a9886202a2347c0410d1d1aae2d185528d4f1b7c11b43338dd241c2118cf6d066608da0a0c141046208da2fdc0410bf504860908a428d433b046ba82611ced1a5601d87208d1f00e401e8cf68ccb23dc561834b15cd194628f86651bcd048650b8a3d02422522325cf3d177119067448d65074e39ea2d2cacf11ea0d34568456b9356291451e823d143d08ae463856b118e1694115462b9a3200dc6b345fb807634022f4ca29118a0d3451345cd847e09145324557a01a0c342ab84ab158a0d2457345c79a2e396c17b83011cf63a14236803b01c10d1e4f389dd068e27922d5c9e7095627a22cacad3144612ac568455980c207840648752884f116c213401380263e922abc8f9095623ea2aac06b0a6b1294033401785fa005a253cd731bca097473a446584e20a4c151408d84c602342de835287ff0a24141418d8ade06320b1c55902c50ff62ab825487bf06c47a543d587be0f521fac5ab00190fae042807f010e003401543af8c263f7a19bc4db066d07de0fb862a86f335946ec82631d110d4e7558f930bd2398a186c3af144d005e34a8221002d0a8e27e8023001a15cc23284a6802f0a8c0118619098e14f42888379002e0f142de80790822175432983fd05a30b441a4889f1166321c47e42a380460c0480a869506f213f4006861f027e0bac17b801709da01bc28e828f0c860f1c21290f3070a0ffc1518a231456250c5b88a2c8547194c2fa84e106b20d4a0ccc3b3022a09fa00bc02306020f342a5869509fa1434006830d0aaa18641e2802f002e1a3c29e854f04f214447b683f5054610440d5819907d6250c5168a13134614d450c455580460c042a5806f0c3e40547e9851106f209e414186f1075e1c5a29dc21d01190c362898301202902366ec8d171cf639f47408e5b1cfe0234186450d80223dca26ccacf157a0d2447a44c19a2e3a0473d8e7d1d0e0e0c73f43c19bba377c6dc8de10126372a1d6cd671bb60974738436b9d32376c1318d6684a30eb45134023898208841e084c104363f9470484bb06d6008c25e82510a1a353426c82848a1b130407c82210d291306260864084fb1b440e4827c89831b1412883c100460dac536854b050a0de480a43d3959e25cc4ef8c8715a90db61cc864b1df1094612883d285b733540fc8df884a30dac29d81b906da165401182510d5a040c38f82db018e143426085548b2b008c13882750166073405a80f701f203cc353874c8a77094470444f989ea088a1b6c3d304a2008c13884f90c3e06e41b5836d04450946110825088bb14ac297849b08b909460e682510a5614bc14986a084a3008c27e81cd0c3e0dac0828553027e020c12843c1878217ea0cfce691da2067c72044b18dc225f208fc11f03510eb63288a2c86db29b404e853a86cb0eb42b9402f8c32171a011c3d3004600bc1b685cd0996021c104402f89621c6a011c6ab19c6008c38d85c50c3e1bc401787131f1e1aac1b2859501660dac356871f187e10447b683eb026a055238dc6ab1c111bc650a8a41147e035c50e46ab844200ba350c4bb0ae5165610284b0805f17ec01743ff9d7e37a471e86f11d3100be33385fb051e16f42e2802306d638241e183cd079613ec2a981390822168c1f5802f07fe06b45758a81154a14d609a906287ff265c2468986805f272c4fe89d5005e27fa1fecaeb159e12344f243e5893208da0e5d0c30411008e01181cb0783088467141cb8c82021c011416f93d22bc482c8aa882ab1aac6608e3703de378a0a3cf0f0b2a3bdc1354129884a04a2011c28f06d6008a094c00b07fa0ffc4f5410183f2388a013c4e90445008e2638e09200a0f0c30c84c70a7a1444704853507820f3421281010396008c013846301723db411083cb07ca0bdc38d8845028e3e5c20881290d42099a080c619098e14f4288807d0f42020c2878e0909fa13ec29a83c1079a10942b985bd082206e409c821d044204040aa816f0b4604a439682c905a217542eb83231e0a393c0f88e1085a325c45648c8713b905be3a2816e82ab06940aa85ff004e0b420cfc227033d1a3e0e48619078214e41e6854b0e5609bc2e3854f1afd1086210823682eb18640ba45cd83761d2c30e83bf0d4e1a3c100820319c61734082902b16651a3e5e38fef079a09ba218c127086112c62e2828e87571a3c129431f8962406418f42d985b2376464d81f31b79))) (q (ReplayFast.packedGroup 6 0x3cc1e185bd011211ac08d80a8828b03cc07b83948113118c3a3860b04cd018609080130086018404480f71ebe086c2ac412185ee004c0378145051e056401180f901e63f4c31885fd028e0bac1a0821b044215642b48605120204820a3c013051e086c2ac8e7b04f217ac6ec4145828e004c0ac80f901e603dc1ca807d02c6052c0a24163804611ac0e48451039a118c2ba833101aa0c9c29287f6828f056400980f900fa03dc07983950166010c0b1846b08c2051608e81d7028e06341e3408d828a02320c6c40f2079058e22881cd08c615d405441598026010c6008088829b26cc12089e6823f053417583bc8237046c08f41538a3e3a1a0a3c2eb0d190486329812081c3051c13583a506d9035619381fb03ea1cba058c9471252250482c894a8107284c51689a3031a286203cc079010502766a28e1704c237ba046c16f15d1004e17e8012802f058c18e401385ee004c00b8f7f011a154c062815881070ab4345812b1156090c4cf40798a0209142e1401785d61434009808d037a0562009c08d09be1aac18080130106023400b8079013a2f14316407985d6143483891068027020c0468d1b1d1e00ec00980d91efe154c0a980c5219a39748838eb308e60382009c0831d02020c1758e9b06023a3c03c8eb308e6346c01d82bd0d7a19dc3598f21002637840588447051e194c7d780d480f3020c00b830105d63a6c7478de108f6023426f850d06360c8403c90711ada027471a865317721b2433b8976837b41c427c41418bd63a3a041c2f70602078417580831fa6005c0de814101063f4c11541e181060864175907102a60c8473d8d171d0a39f401d846d057a1acc3128bb91c5e3ebc7f881e10d2611242298341033a06947af827d0c9a0de210cc0831fa6023400b80ad09ea03642e341bd82a606f20cbc64b034d056611184eb043102763428ff081070234041809d02b2154a0b1c4e30c01027604183c502c60a2400b809d0666065a0b1c0130106005c2fa4083810605060468a6d079606e41928553018a092a041c30101060bac00b809d20e201e48798163028108c647a857d0c1e05aa0ded071032f17a40b1c5cd11f20904468409d8a1a0962041c301010602740a9c0cb0aa5027617b808d002e004c03c8153207a0efc04e90f30509054e175808300f2004c286907105ee0a3c0468017078e054c2cc83bd02c6065c18985a5025e15e4241821881070bdc147808d04fe40f431081bd077e43cc09c82cb0106154c0628a6d220e0c641188f9507ae09d422f42cba07a04e4046801700260274142c2670b2a163a13fc22b0aa6031412cc08d049713d488382228457005c056c0ad0cc904be09786ae83333db4353415982b2168a0cbd07105960ef20acc4e309ce16d2097c3d704cd02761eb838c811f18ac01f803b19e5023604e808f1efe005c180808d025e0f1409c8577070a3c2c6d485950c76170c120869a825f02740478f7f002e0c04046806f025e065c1208a6912a2298c0ac89b2832f25ec057cae715de321c4f3409d802e0bac047824b013a3f4c302808f013a1bd47e98301011a0bac7bf856903c20dc41e3409d802e0c04046809d015e0f142bb81390283250c5148a23145604c42928b86815f005c1758683011d02760478553018a005c180808d1efe01f417b809d0446086427482a109ca05042da865b015d02763428ff1015e16f486d408f811e0bdc180808d06b2023c00b8301011a02741e283bf00f243cc147833104e22f1451488c51456250c5118a2502cb184c0d988ec813b023c00b806f013a04ba0aec5eb1c3904be51389431452185c5fd8508813b023c00983010ca63ebc04e865281ab16f414483311f421154392409d813a16f414482530661027614782710aee0cc2047c01706020234175809d1fa6023c06a80ad91e623e41a48ac4813b0bdc00b8301011a0bac0568223053e066404e82d101aa0f142bb812e81ab17a4573824511ed02b617b80170602023403784ed015a0f1403c828f0aee0e1406a863b145a28ac5bb8942825f0a3c1c280d5144228a41a588c481ab02bc13883270a4a07ec2e18d50815b005c180808d09da004c17b82eb015a0cf419d907103460674349827f01aa16f414480af04a62dbc2b540d586760cf430381a5051e0a1412c844d0dbd02b600982f700de08ac03c80d50b3a0f0c2de8289015e3e8422a848b0e4a3e5c19383750a4a07ec33080ac81ab0a3c06a855d15f6155c20985a70e7e19640ae812b05a2279206ac22b015e09c42ab8326815f059407384e0811f0cf406a833a811b0bdc0468eb11a363a3c7528e8108da00ec15e808f0d7a191405782f71d1e346c01d8eb108da0af43598f2105d63a6c058828f0b7a01e404840b19bc209a40588e350ca6036a058cfaf04e235b412e8e72811b0bdc17580170a2a092c04684c1070602c41e283bf0b2a04e48798267071e1a8428f8ac5070a3e4a058c2eb1efe092c00b8605082602c437183c303c21944573812f15de355456840b18c0a05142558ac515de15dc0cb408d8a2a036417b82eb0a76023421283c50aee04e410e84c306d617ec15e86b30d6a1afc372835306a2175c1918d6904c63772046c5151efe0bac17b84230dc616f40f0821d02720f041b581a70d66189435f808d0161108e17585150496005c147867b0c0a) (q (ReplayFast.packedGroup 6 0x98c64b429782da0c4c1938657066109fe1fe8f470cc5019619d833d00ca3cfa12bc2ef013905767318e3d1d46024c75541339982039468e41218a060276030809d0213081400940cd8e4a115483f409d8212136c421806100260274084828d00da04e4143842704aa02a204ec061013a004a058c9a30266288a04ec109050e109c12a851900c208040668087042e02c40f5828d05fa04e404e903d02c902761f78257043a1c4c1c2815d02420ca40a283270bd60b1c04e427d9bba19fc7454257878e10241c38b38846701141d98f1f022e156a084c06102120a340094109884e1a14030808701620bf400981eb0402088410e81391f060a1c150824702120efc81e859b081e08dc1ed871306620514194832706ea0b1c24885250ada170c67c4109878e02a41d48331201a02b40a28329064e0dd419084910b1a14942b681091a2108be74a867f1bc908b61568e8e842f02141f5821704690336066829684333a542f58de483ab033c0ea833c81e7003487881d4810f021c00940b185d6018603080f30b8a0efc1a78287016107be6f48e3d03de331a0ecc0e901ce31ea058c2a10161028e05182d9123d03ce03080f30049072e0f981ed193d03ce03081eb051a080c2bb82fb05d20f1c10e82a1027211f485a80f707a60edc0794165815a0cc2058c427093203da030c061044202c41b4810482c70cbc1388312828f0e5c7149103194902c60308221043a02c4333828909da04e42bb8147065e175419786d50aee0fbc1df80d302c606bc0998973146e286c51d812b03b2184c51c41338266367c2f58d5082c726ac4d689a5125205944d340d39132233c28088cd1156034c461414782720a2413880a9064e05b40ff86d5028e40f4172816301c618f20b1c8cf066a12344554147886a0c0c1df855481a706b430681d8818f435c1238233075502c610480b106060efc29a81ca81630a1c213849f04aa0a1c61781eb027202a4193816d06ea10d417283290162038c22786b70cfe0e841d18cfc8163140432384790f5e3542030c061044204141a28f4f018e167c7a8829f0d0a019c0f2814680cf0a1c19c820880c30184033821d068a0cb2033c0610442019c144822f06063c642de8139065e058c04880b1045a0cc409582570432034a117c0670512018414f821d04421a1413f81e3028f0cbc0de406780c20a3c14f821d044213b4342849f045e0c0c1a0832f028e019c1da827c868309c44f9422f84fe08bc0f282710eaa051c189c8490151018610e8061068a0c0c0e58fd901590b6645f892720b223ba051c3411ab61d044578ccd11c9018610481eb053e0874110849f00c20c0c0e58fd90b5a09f2030c287084e09543428209051a09fc0f48339003601943aa806105b2028c070800b0c8e02a40b680e30d6d018603082d985b20c4a116c9a1134a26bc11689a882c7058c44c42999b4e0cfc2804235853208d21a8c1ff03f63282132c2651349072e14381ca84fb04e420880e1001609f2117c32f028f02c45bd8a270ad608bc0a38163016108be5068a27045e267a1a0c89b114e227406b88a8867f3abc69980e319c1051e1218146843310bc07182188113022418140cd89ea033219bc035007e320208ac27121ad044e63b88d70226045432e43358bf218d2199d0c306050cb605685e91fb21d3c19743238bd63a2a18fcde90bd63a6218ecd010cfe346218cc1411bc10c4e835836e85b301b405442d183d20a2c0f242cb9696378475881fd197d0ab633f8de0850b378c75c81fd198109fe2ee858a81a7365c33f8d46819f033c069427d9de219fc70c415d82ba1a6213cc253048e095408d83351be509ae00d907e84cb28e451a8ccd1475096612a8df3048d03ce6ac80d501e617ac6cb8d571abe36540498d92804b0cdc012422b845613ca125c0bf07d908662cb86230cd634c20fbc1290dce2baa086cfd30219067e5098943144e28b40a18d551445058e46788c9190e22aa086c51d0496135412c821904ca07dc172810d033e33440b18d26833f11b40cf8cab19a615ec65b419f88da09ac0718d0d033e344a135c03508da179428b8e42821b33647238d2b1db639ac071810c84cb135428e82648433082c10c42659cf638bc7428dd9017a124c18f424b849614c4265825902b213b401182d9119222ac467823d11850966110824a83ef0874125419f844e07da077c0ef21cd058e0718163033d092e125820b09aa14e41a281bc8497187c01184cb05f63cac16c830d037908ae79b82bc84331354011851d043208ac4624249944e28b44d1823d143108ae124822b01ca33442d08caa845731e4693803504563432124ccd901ca34aa115c493045508be11e8a10845734ac2b88d2684330cb476f8ed31c8a168469442138c2a09920d8c1b70362225a0fac095016d078666d8263191106f650c89a3145a416451341639cf633440f98e4082b33e141178e8082a7126c259414b80d23fba0a3c507049105163ac864f0b6504867378eed1c9a024c77540f787ee0092079c5e30cc2381470080931c0503560998131125d022619f8fba80fb054c742406189be084a009c30105ee02240ac81210dea004c07b807d028a01841ff83c501e60f0c2de8411028e046c06a85d4828f11ac12984630c16038406a87ea81130bdc0ac81210dea004c07b807d028a) (ReplayFast.packedGroup 6 0x36400041459bee39e40a98ecd03f611bc0a290d11d8505160a98ecd1bee05140998e791d9203a40ad414582ba3b14077814482bb05740998e7905ba3b2407482e3199d05766fb8e7902a63b340fd815c826739e46fb81531d9a07ec099815d8bd63b0a099c13302b70bdc66741339bee054c76684790265054e73c8301199e054c6fb81f908f60bec1748ec91d8a03a47e540ef88de07f4077415385ea3b0a0a2c2f3199d04fe034809c827b11cc115413385be3b12097c52108d20cf4220822a80ef111c03b8671088212ba00bc01700420fc2092c0e911f1033e0678fec824331cc3a1411f810e16da08dc173057d040e0f5832c820316f432640f7889a1124135872481cb0d8479540bb81763d9206fc19101bd038e38486550286056a03dc07b002503867fb80130209034e0098102818b42342bb8026817f1a3c34a40b98372028e0438ff281030804009406980460002033ce75197207f46eb406189ae3a5a013c139004e16dc013820303d6008c05a80b30442086c2e8808100c20a1c15088b104b2023c01180d905f60ba4033833106ea0ca40b6841300aa22e40988f751a9d019e06c863480c3009c25f84c5099a0204101821b0ba202cc0f5802306d2018461f8287054240f40c6825905d20efc034871300da019c12580b9028a089c1ea408185ea009a034c0a31ec1019e1c0838b07c901860dd80cb06c6040a013c027020a0184013820904e206e47b480be80c30a1c01380b3041207246a68c3f010206e41508f691eae019c0348325093a12b422484530636176409283871fa20182013c0270046095a013c2e5004d02fe150827e804f0a1c0dc8209017e167c7a880fd00d2009c150849c817f03d414381b901b2046c177816d01520dd401a816d064e0ca423c86690d1102f61dc860a8177072c6574027818a009a051c6eb0331013e0278ecf1c5609746db408f852a3c02045ca8301ae2a9a012c351004902262be81b113c9021637d8749193a07b4656407f817a376c2378e9480cb32141568cc680c30ccc0448208801f32f40728d188003000403082d900020a340074061801e01842418065108605ec26e813c80cb00040078619001a01842668065041a0bf444a83cd01160d942a784b880cb003c2de80618002003c266821d00c20274106820700fe12d4842861b033a08e434b40618002003c266800d09fa13ec1a0400f80c2003c86d4061800202142bb800f013a0bd400082f704120b7c1708061050e0a7c1508065018e023c09c8164811f0efc34f845309450186007800105fa0b1c1778060801f00040078577010b0b640f58334801f0004265800d0146152c00780850176047c27e80851fa2132c2bb851d03d6088417583bf202a10442b086af011d02ee000800f014615dc110821d099613f40428fd104020f342a5851d03d60bac1e382a30b8208cc28885610e260c5c097822f063a09f4248856d06d5003e05d80010996082405183cd0aee13f4006833b1fa2003c30f8287202a144c24e40bb8002028c27e83c7099608241e6854b0b820c54143833e81470bf400084cb041214b42998367068a15dc27d84fd0a3a07ac110800d05ca0f1c13b842107fa04e4051408f811e08bc18e827d092215b46ed846f016302ec78b40a398ea0c9c05480a302da0ca4071844f0d6211bc05d406b85b63a02000c06b0002087400680b1069e16c42df80f681630bec18082f508fa13ec25d852f0a5604340a9845d04f63f6c0d2828080d7004c000908109da3f4c1244025820233a2008c5bb1f8100060008011004900060358001090a004427f84dd02f616d2035c001090a004427f806b0026048421382a121b609d414b80a880230044263800100d60f14009848509f60f342c386190a7a143c7e8800f03ca0cbc28185110442104418682b90531004600082f5002236ec30f828f000212140068fd1001e0bbc80a813f0a260b7c16b83c680d70bbc000401180020fbc00684850026088410e84ed1fa21044007801106ce0db42e084550a22144c7b681e5065e15dc06986d505be01ac0ae80e901ce31fa035cce51a6a038c75a4001816202740008619098e004c09c80bf0a7a0c0c28985bd00d60cbc2ea40bf813a00041e28619098e14b487981390512091c0098313033d02c600083c50821000604e84fb09fa004c110800d0aee0a3c2c9861f053e04e405884bb0a6214ac12d8573017e0004149840f01c210e40058133060e24444878ccd116d02c609c809d016236ec04e81390162004c2bb83c704ca003404e84fd09f60a3c09c80b10b2615dc009833906261752058c577002610441b380d1060601ac19786d501610db61b3861d09fa15cc25d813e86cb0834103807f09390cfe1008f3f218a0cca19cc5330a5a0b942324133867e0ce409941dd83ba09ea16bc5270c85099630f83cd202a0c0c20e851305ae0ed40f280e1065e099219dc4cb04120f342a5833b060615cc1da855b0a92154213bc1dd04ee0d9208fc1071e3e047a079cc0101e5019637e806482eb11640ba4359801a008c42b43538342102a1a0c61b0b9109ee0e6827a867b00d42f7433b897e0c0c252820886670ccc104433981d2039c63e41b1836a06c219ac3851bfe17ac76c432d8026420216cc2f505ee0832163c2fd2105046e08d825284eb095413a83f6855b)))) (q (q (ReplayFast.packedGroup 6 0x3da410782db011b17a4128402b805602340388aab13a603446668aa48057004c00880ab1ea206e406480710b3a0a3c04483f512f602d405980e915de279c230802b174e075c571408d811a01c43098013002202ac7b483451ea206e4064859d051e0fd405a80b301d225fc4f5846108d60344095816703ae2bac09a8290811b173c04680710956004c055859d051e03440088f51037203241fa80b5016611840d480e900ba039a074c1df04361742073c567026a0f8a068c01300221bdc055c0710b3a08f40468245011201c42ce808313cd029e47e824515dd0236038859d0465022630f80110a26008c07480690c3e004417d8f4480e3022403880a7098e0224046814d024209144f38aa70afa02aa053c08d011201c447e8a2d048a131c577408d811201c42e286f4811328ac00880890046021c7b4836906be0232044caf1002223ec1228aed01a2187c574817f155227a4044861102de0d1407387511e8901c603880a1810627a2038c071002602841e280a70272104409689e513be04a4098817a825b1044095817b001604a425b40a7802225fc49789791ed23d441a280d5014e2412050c3c500e2250c00889a3035a28b40118a270802028428c860514460f4409687071ed63e6450c40a1945a00444d18a270802008c514860f1fd2083c50c842b04a101c600880a1145a01c40a6c8c51452183c4a189a3143206cc0b58a2281430284090824515de25ec4f38aa7036602ae055840315a102ae4bd812b20c240e40558a82824323e447e88b30462239a055c24d0971028600880718002079a036c13906250046038806d0022008c47e8a69047e28b2038c07100da004401180a1210a30bc0d588fd13d62bac55581670156144456483490252107c21640ab8046000484e40a18022008c2658001032501c64bf806d8022187c0d78071014224bc017806d200e0d14045d05912cd00be497851d06b20a3426480ab005e022c4b340a180e206bc21280110a3a0d640da814d01420a3426480ab005e274c2ae85cf209e123c00540a1802205340d781b500e2187c03689e9200e159c1a280a10242043c0b489e1095215fc4e28193050e0a0c79c84fd03b9053600881af00e205340958401127a0f7c0738180829b14741ac80231166333447d828d099202ac017808b11cd01c60d78011004605340388c87116501c60088023044e00040384227844e06bc0a6823f162e29820a6c14d1285089e4d9823f134506be11c8227078a06ba11cc011004608e411ec083116508e61138233047e020c4d942338106268a0d7c011004606ba113c0110a3a0d64011822712f22794044812b0466421414684c90156066c0178aa5027208e4176824d189a2b3a11ccaa5150242c431c4233844e020c4f242278022187c617806d044d08be06b862713a506be47b8a27047e298a0a6c0110046254411f889e811715740b840118022053447c85cd14522bbc0458ae7035e279a045cc2f1fa62bb4143808a835f06bc200822f15da4214146897b033604ac5539039092e09341768a82845f100430881af0ace2a9c2e781670c7e41620a6c14d14d2053400888d1048a283c4d98a590c92298c6178fd314ce0a1c06b8a4a829b00441218241118a22cc47388fd029a0a3414388fb01ae23620a6cfd311ee4164291823c802300440a6908d125e277c4f489eb0aca04e42bb8131016105360a689a2810704e406a8082802304e406a801114c22b441208a23211a020e1c285770161004609c81b9002202c41c290850dc615bc0418aef048229a2008c1b90aee0eec84286f50dc600440f182070105035609580d512e503861a280e084570004709422786ce401a10ac5390159081e0f58013065d07560f58012836311cc34083ce81cb11d42378ebc80e306c451689a300e2289c66684c7145501c60d881d5128628b4507829d0fc21f9401188c501ca288428584c7077e28ac0388a2483ab18ec30f8023068a3cac1868fd30b8a072e09c85770daa02c20d8c539068a2ec40de419f88da40c2077ce1d1e1a33947858f030a4203ba0c9c5610325066602a849503e644620c6c2df053505ee6d881ff191d05ce154821481db184c076416d84e2146a0aec15d178d039630e80e4817f0adc05f412f80860752092c369031904761df835281d3000429b409fa1760f5c22d809f07220dfc08e40b1816203a41748db481d305cc6db80e91b3e02c4175812f192502c60cc8da102e636dc0748d9f1b5204941808db51aa2147c058412582f605cc6db8da902da324c6bb8523024905ee0bd80e9010e0c0a0bdc301192603a40bd8d9e83330bf464980e91b3e05cc6db82fb1b6a04be0978d7682e703a46cf8d51008211ec0b98f170cea1aec31b822119f905ce6a88d7703f207ec0b940e985ea03a417b8c9281d335dc0cf80e90331067e6da819f08f235420cfc2df1b4106661778da882db35440cc8d9f05ea01a40b68c930a3a36d429c80ef05ba36820cccd7702da115c649416d8602008c0cf8da1033200040b6419f8602008c0008542833335446cf83011b6a1474058cd77008211bc0fd80b082f7354422b8d7682e7324c1808db482db0bcc29c41658b7215da097c035025d057606480d282b7009c106411f8442047a0a9c3bf13c905161a683c513c904ce73c81531d9a05142908ecf0266) (q (ReplayFast.packedGroup 6 0x32415e40b385f6037204ec411002a105400889e5013a05e45f4409f824e027604e8415159e1054003855d0be2063c0c585ed15d62fdc4f2409d81ba106c20c835b077e2afa031c4830a6613fa02cc2e501b901160bc84070e021ae415d4039808a016400a803916ea0efc20a89e502f2104460c405981d60d5c20d841906b62afa022c2ef01d500e60038045002a0b9400380391f9e302201cc007007201167e783768073001c022803908fe0274364867700c6307c02c8531216a303204ec05b0139018e0228063013b0bfc5954063808a2f743518ba080b31b0c3678311043a2f4201cc04500c6021c01c8001183d00e660e8469174200e402c8bc301022ff2031c045183a2424312871d09222cac04e8119183d01167e78006805b242402d8b3e803f151c088832a802b00445a84007802a0bbc059802d003e001c60c83a502722dd2003c01f005a001c05a80b2803f011400f802d013e00d407e80cb00c604dc0684063805a027c022803501fa007c065809d00c631a2068c0b308ee0afc35986bf013a03a4624831104362f62065c02d013e011401a80b3023602740598b8901d22e4204fc01f005a001c04e80b316a6307c60c8481181a04dc04f8b74808b011407c8b2a808b00b400a80b3008a0e840684045808a007c016809d01ce31a459d80cb17122ecc020806380c604dc62140cb805a0054059803f05ce30c406582ff18cd03e617e801481cf039c00a80f585fa2c8a073c015013a02cc02080e905fa2d02022c0b308ee00b4003809d16c62d741d081cf0e02122200fc01f008a001c0438b1c808b03e400a401f805a039c00f8015000e2d4c5ba80f501f6011200fc0070166048400f80b587420e6c05a8b5d07e6317200fc035002a02cc07482e51862016c79e801e81d311dc0744121813a2e4404e800716c601240908f1f18c5048618580b2823704b408d812081cf039c0378023005a005404e80b30252307c60c8bfd074a009c5ee80d70a4207fc51b4121802a0274090412d80b63cf479a4129802a00c40598127016a11dc04e82bf0d66189402d811b02430b9461b411b816611dc15f86b90e0200540e782e51861039e093802d002a02cc07380b5007e03f407cc0f900222c9a07ec0b308ee001c04e8b6316ba03a608d81ce81cf00540038b5301f22caa06bc2fb183900b600a802d01ce044c5ba80b3013f098c5d0402d81ce005408980e7002a0bf400a80b301d20b0c01682e501f900b605980e90586005421a802d01ae027c5c240d7874e3cd406b81210d6500b60598015086a11dc01683a703290486312805b166d00b658f8b7d005a016a07ec015086a02740598b79185a30dc1d380d700c6309a074c035007e2c7a073c00716a604e45a48007007e02cc1d3801505ca2d5406582fb16c1035e20b841507ae2c02031d12b061100560598007059e0c14131800304be00541874007800e02cc04e82b500c60d0c18280d704c6000a06bc5df01ae0ddc0c680fd0562177c06b837708360bd4475835501ce0dca031c0070166027415a80fd05620c14090837700c60acc278825f061d018e238841b01d2018a090c0fd0562098c250800281fb03f4075c37705ea0bdc1aa8373060a0b7c02880eb053503f601d82c081d311c42f340e782ae0142003c09d01ce0bbc17d82e505fa307c6048c1d1656001c5ee40e781d20b9407380b30076027407e8c3701960e9c09c8b9081fb11dc2f0803b1efa1acc35c86250e02242461380fd11a630c207ec417082a0f5c21a8ae081d30b9401d809d05f60bf461a8c6f167e3df479e805a81cf02cc01d82c3013a318c7be86b30c4a039c1728c2c81cf242402d8c6105fe2cda06ec011073d035e20b841507120e84348406380c61b2c222409d80220272069c2fd1655034617e8b3a813b027400040cb803e032679e8908813b008c5ce80c9013a2f6a064c39f01b20bcc16e8b2717be11e41788bec816b0e841d38b8880b7106c20c88de80b3124420d841903e2016c78b805905a50156020841b083207e402a8f1700b20b32059c01117e102be12e8263026502ae2f985a8814f03544ef404587f6011402480fc81431ca4214408d916627a44ee821313c9022606580d2805f06d40d689e4805700047fa4011805600440ed802f211a020c038c9c513d2274c06b89ea805f00ac00881db005e01c4146808911fa2aac5788a8704da27aa044c02b0022076c04480831389022611780a080e300bc008802b03b601c47e9851d00d210dc0468088805f004401581db096225fc617828d12f200bc038408d805600440ed808d150a2a1c66689c4811b02345548af113d205fc24b408d805600443a080af068a144c37f4089950223dc4f28ae904da2a92038cfd3024201c44bd897f12ce24bc324897880e300447e9802b03b601c44e289eb13ca050c6aa89de80e300440908fd30056076c0388a8314f62a043248a8680e300440908fd30056076c0a18071154a04ac12780dd17e641445b940719fa604e409584110252363a015c089041e01c41a2801301a200ac12882fb2101022603880d1005602240088fd90c5e0dba038c01301a200ac04480710b3a00447b4808d1fb202b40de8cd5014e159c0ff8ee31f823b7a046c01300223da401580d10112083c0469081015616bc05640ab8112034401580110026) (ReplayFast.packedGroup 6 0x2dc00a82f500be0a7c038401585ea017c014806f00c619f404d80970042006417a8209001a012c3698f1305de40ac0678449002a07a41c98603020e3ffc09a82c880c7012c05b402980de012c7998029016e026c08e8062805302dc010809701363e5c014406f80be012c17a83bf00dd01c604a87110bfd01be03187110bfe02da02fc05f0096018e14f81f480bf0bbc02586d305ea0b7c0d0819b034a235c789902b0892113429c8679017a081c02f821b014a43c405b8029046a04741e285ff04e602a403c81ca80bf029481e82b90592016e18687030bd101660088d6480ab078c103404983c2326a021c039190207b4641402f80d214e2015c0230055005e0248043004622cc49781b3002e278401789a300e63f7432c873f0b06277c61d89ea8087012401789a313ce005c4f0804311661b34497404393ce012400b89e10b06167401789a30b5616a439f870d0e7224bc043804313ca1d0c1a28fe1068d010e0248613002e27842c1808706d23da44d9829d0a0e000c4f585cf13a500be024859d008600bc3108c4100e100be02189eb0046005c4f08049125e160c4f2802f021e22c41a34043802e2784024892f0b0622cc0d9804313ce187c2658055138a1c3c4f289eb021e057c000801480ab22cc02189e70996187c024892f02be08ac00089e5002a1d02021c049125e06cc00b89e10b0601644f2834d021e27aa00bc049077e279430a80551166010c30f8017125e057c4ee83491cda1c14343805f00220a1c0ed869d0eae26ca00bc0430c3e0efc4f28055116601242ce8011134624bc039808d0a220d7416a86dd0e0626cc02d89c50b321a3411b83e1002d016e2c286a90286074c4e64043925e279c1df89e500aa22cc024805b0086268a02dc049077e279402a88b3069a1d0c382868700be004414381db0d3a40dc4d940598092167402d405580aa008c1df8347068a02e202ac0490046279c497859d002201541df89e50e861c2439d805900de268c03180ec80df24bc0248c4100bf1d044e24059925e012400883bf13ca015401189e70c26021c2fe84cf13ba14141d78529134612a43a0867d1389015649780490e661c343a18152809324bc02488b300aa017c04e842513d20a340dc8059068a02241a3405980be279c04e805513d20a244e281430c2e1bbc09889de8093015404e805f13ce185c4f4834d009101564f486f51166277c04e805f13ce0d3402a89c5125e185c071873080ab27a402f89e700b227a402a809d00be279c212892f005e2d1c38581510e12195403789a300e605f40c8907c80df027402f89e713d2004484681db116626cc36d85070e0a1a1c39e81d107fd017e4f4806f00be2772037c09f004622cc04e89e900220d24059806f016a268c1fc84cb0156082c0ce870503a21a1c06189b3031210da05ac023116601cc49740b3804622cc04e8349036e00447ae81510e1602ae04e8023116606dc055409f813a008c45989e905120a3449789c5134601cc04f8023116606dc00885130a2226cc4ee83b10692402c7ae409f804622cc4f4828d134624bc0398289138a050c04e907d0caa1c240db809f015705244f5409f93d2131c1a29014813b27941e289e880c727a428e85ab0155016e02d89a31fa60a1c038405b93d201cc0b089de80b3051402ac6f511650126144828d125e27144d180730e31011e02a804705fa132c024828b041901560118c00809301a421b84cb1f6a4272023c069098e079c30c80230a6e011c17782fd021a30042934047804601a426383670b7a079c0ba8c0105a2081c46b84110ba9011601982c4808709141a6861500e6037c83a403983f207cc69d402d84de079200fc5eb1bcd000e0018714802b0d1410a4007800e1b5c6ed4007808200f46b34005815209c41bc40038166000c8798006800700145ff800305be0b941bb4003803e0b9418283550272000c00a82b1076a0e3c12e830e803f00140168b2f05ca0dca00ac39d11c20a9a002c0dd008a001400a8c1517ca2ebc23d805505fa2cda00ac045003e03740168b2b00b61b2431986c30d9e005460f86250e3a2f747ea80d6802b0114003854d002a2f7410f8bd103320c445e18c0d0392430426f804707c2018c137401f8072007c003854d0af216f42dc8c048073007c003854d09222424312871d005a15e42ce85bd173e176c594402d85fa037200fc0dd000e119c23f802d0c4a1acc0d3873701e9001602280050072007c5ba40398072042c37686c1000a010a016c2fd005900e60028377003e00e41cc90af1831010e0248376803f00141bb8043003e1bb4360804980b6034a021c12717ea045c0214045800e42e400a4043802a31dc01cc015000e42e45ba4005800a0e7401c8045003d00e601c804300b6189435983c88087005406480490226027201cc0590072005402182fd013b03041874059802a0dcc0898b1e80730bf40014005800a1acc3128038800b105c20c804506fa0dec002843f057d011637686c10073242401c805b005a0bec1b9403985fa0c041aa401581ba027421a80cb002a00e401d8417082a016405a804501ba027c1728b78816b027c06e80b501a20bec5c640d1802a00e401d8417082a0112065c03901960e8c02cc059186202cc05a8c668197027c02c8b79016a03260598b8c816b00e423680150076))) (q (ReplayFast.packedGroup 6 0x18433786750c4a1aec17d82e90012021c190809d1efa3a2c5dc8e3080df05940008de71b9634fc6f48db909a601d2030c3bf0d8a025a001c0050005005607289768007004401880210436008c0008003044a3f6403d8209002a0abc112821b1fb200c410480150022008400383ad00c2372c69f8dd70362377c7b0844b08b60a342ba83d880c3008401881eb0022082400a85eb075900560108011000e00c40f5821b00460184392812302da116c1338f6106d619fc6e581b11bbd000e008807f0042001c01881eb0436022c0308115041201bc00a80851ba2377c5cd8dcb1a7e37946ed8db9027a0aac0d881c50ba6124c03c822900061aca030c1eb0046000474b8de70cfe0054030816d0411022e008803103d6008400b83ad0bd6035469f401f803e3a5a042c001002a379c6e584f71bb501ee10082168063004404280310042001487986f080630214010821b004600940008de71b9634fc269803102ca42cc03d808b1b7101ee0b28de900eb0ba46ed80011bce11c46ee8f3504c21acc6eb8f2100f6036c2a0813a8063004c0108d3f010a008c0128005192e376c01883a7014900c66ed80011bce37942348031054e1acc35a8f210c5243cc6f482611bae03346dc80a300ea0f743638009053e0a84134851d044a09e2042c095010a02968798de8810b008404a8d3f00460094042820704c203346eb4085812a157400980211a7e00940528c972166021403940a58382071a04ac02121e60252042c039010a0e9c0f74095804a004c03281fd014a163c045c1c10151008601088d68113008426c400d801a04ba043c0210159009e01085e8804b00846004023804243c2006c00d0043022404380c5004600840458027010e3da40dc8f57034600940a58154811702542084023812a002a010c0950116021c0138023004100ce28e8139006502960f7806504c600e2001c4ef0005028e6f28db91bce376c28f859081430c0417e802e813f0004111403b9a2e39ec01d809e806b3ae47498cc1006a3a742c48e92813f39f474285891cf502767508bb91c75024e0f585ea8117018c013c09305f60da404380270016104401240278dea16f41e1908d03723d7c1778369068a036409c80110116289c013863b14fe197c2fb409b811604ac00b405b80b6350204ccc8b04ba332204bc26700e501e6249819e80d334fc0fe8d72804b0094142402791ea02240348087004e15dc00883c500161044053853e80e70224034828d012501a604983c50126022c03486e314fa2b540058017092e2a8a034c8f514460044009808b00e6029c09c8c84806718ec1e280130b8a0ae42ce84111b62323c21d87230cee352c01986b11ae1007630f8f2a8003000400e811f010e1bd437c80790206088407081bc803b021c09f82ef0039011e03480470a7101ee0e18172806f02fc01b404580f63002020c04100890246011822a807300e47b7400f83b2003a045c0970372024400b809512f2022c4bf4091812a25e404883450146101204bc96712fe02544bc80910862416400b4089802e04e40444091812225e404ac3c50127020c00b40918046227c0db897f002e41e41ef87050e0e1a947b5896702e242441308f98811b0bd4014c2f700520bbc081820d118a00140ac402985de00a2005c1f70015022606a805880f3008c86d815a803b00740824077890e040200ac01500df021c0794015802607ac0378087002a01dc10280110e4d01de009806f010e00540f580110bd63a5200ac17705e60b8c17c8099002a01e4100807680f30044742407780223a7c7548e61012638e2037c06f00e3004417e800880df0044043800508de004c0f5800111ae001c2f58f171d1a3a5c0508672806f1a3c68280371a8101b60088cba8007000c336406b84ba3212031c0110011013623a80768013013400485c51d010026026800900c60e1475a40638b7242aa026c04d1bc23a0487986d0809b378403182cb00d601340a0406b9e3e0022025c0f71f6100260368de10da2018c65f8de1006601ac75882cb00ae01ac758806d1d6a3ab40318cbf0cea1aec02580091d1d012e036804b01e101ae03680f11d5a01b475a82f51d1e0e6c031806f045a07ac03585c5037d01be75a82f51d1e0e6c03180bb05ea08b2036d0f31d01018e17b801303d60c6202fc13900b1000e2c085cb0abe1834001854480bb010419b405b807e00f4379404b822e24d2014c00505ee0412002c2f7000900560088eb0800b0054208801d014a012c16f82ef003a001417a908100b600a2025c00505ea0832014c2b91db9007600282f52102012c369815b05de0054011801d00433f84302401d800a0bd4840804b0da6056c17780150572104476e40159fa6001600a801d0376012c369802705ea00141a28021040e05742248fd08043005402586d3004e007400cc3c50465001609c8015003a0f1400c804b0da6009c17a82df051e058c002822105de1b540774005800a02a40a781cd04e6017432e8090803b1044177801900961b4c00a802705ea0b7c6a68c3f003a3c7c7e884490042081c0dc815c8043008c15c80210c0a0b22010c1b9064900761f483e70c06026c108801c8033005409282ef05be005411d804b0da6009c0118f13026a0064302840d02720b2200cc04b0da6005401382f5040e03dc03640158096) (q (ReplayFast.packedGroup 5 0x19c0fe806a801b000c00380a903f2061a000c007000208340b28003015e017a000c13900020044002c00301520594253400183d6000400381390042015c33a86bb000a17ac006400588de1cdc09c800300220eb2000c139000207ac00290f3000e31d402b86730e52000c057804f015202c4290825f19ea01342b3843c801b000c00380988013000c00381848007000c17a80290012000c17a801b040e002a004c00305ea001c106867d00320822001c139000643cc0018165000e0834840800a80070024001800c8013004c007800d0b8a17ac0f58025002a00e40fc8008802b001c03281ed0306010a009c00f0022001c004806500d217aa007c017001a004c000808f000e007417d801500c6003c07f4017801a005c00ec27100330a7c15080c6802f004c1b581f9000e082400540159c9a098c6ab4013800e322c1318cde801b003400385eb009207e41bc400d80c23b62005c017145a006400e8a2720b22862003c2eb05ee0c040038071002607ac00580010402004400a801f00de110c3918677001a04e401b400d8ac63c5c051400b802607ac038800705d60bdc1808011000201f401d400785fa018c00082eb05ee0c040058fd30026075404080110272007c00a800701464414037400b85d60bf4005804500460032005c00b010d00760058026802b0c8c6ee400984c6002400e831f03aa051a004c01d1d3237a4049800b06f2000400a8de90152007474c81090b8a331c17d82e900123a8c0128e3d03de014c0cb834b14510096005804a803b0bd40008015016237a401e8ebf05be0bbc17b8ea30012051c882401b84e2006a00ac139002a3af40b28ec11aea098c6f34015804a00546628de7003a0142012cde71d0e35d413182af00ee3b0200ac30105ee00946f3801303d635d435e86770029009674b8d75007e3cd476081651d7a1b6415e401d8cea1aec1e48e968017007400b80830016131c1448041006500760468011004a0074000851d00da39fc73d80551d0d009617e808d002200bc0b281390c8201ca00ec01d09ea027c01282fd005e0c04012c003004a131c0238025800a00948578011004a044c73d80591d060e8c0394025821a002c02d805d0056187418a8025005900ae01883c6801700ac177802b05ca14742658011014202440f58411001600d2037c1eb04310186131805880bb000425e405b80021ab202ac4d1054900761ae801c8037094c12a801b22110106000817503ce0152018c02f05ea0efc0b28139003a018c04480110c810076000801c80430174020805a8007004401881eb0042086c0118001000605942658203000a001c047806f1e2e) (ReplayFast.packedGroup 1 0x9c8011013634fc000813900050006000800a800700340b2800303f207ec0044003801a05940018007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22896 : (runProg 6 (evenMask 217) (s22896,get4 s22896 0) p22896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h76 h82 h86 h88 h90 h94 h96 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4336 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R Z5184 u78 78),Z1004,Z1004⟩,⟨Z2364,(R Z6460 u28 28),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z7248 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z179,Z4680,Z179,Z179⟩,⟨(R Z1390 u95 95),(R (R Z5621 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2570 113),(R Z6731 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,(R (R Z7505 u28 28) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z403 u88 88),Z4877,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5843 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2806,(R (R Z6903 u82 82) u88 88),Z2806,Z2806⟩,⟨Z3746,Z7768,Z3746,Z3746⟩⟩,⟨⟨(R Z696 u30 30),(R Z5032 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2108,Z6143,Z2108,Z2108⟩,⟨(R u63 Z3019 63),Z7101,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5277 u38 38) u102 102),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6564,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7282 u82 82),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4744 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R (R Z5672 u38 38) u93 93) u102 102),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u113 Z2634 113),(R Z6760 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7537 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z450 65),(R Z4900 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨Z2872,(R Z6958 u88 88),Z2872,Z2872⟩,Z3799⟩,⟨⟨(R u79 Z747 79),(R (R Z5061 u78 78) u93 93),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2153,(R Z6195 u82 82),Z2153,Z2153⟩,⟨Z3082,Z7144,Z3082,Z3082⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4592 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1189,(R Z5309 u126 126),Z1189,Z1189⟩,⟨(R u49 Z2514 49),Z6608,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R Z7333 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4767 u78 78) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1737 u38 38),(R (R Z5791 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2685 100),(R Z6802 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3644,(R Z7566 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z512,(R (R Z4925 u76 76) u93 93),Z512,Z512⟩,⟨Z2028,Z6023,Z2028,Z2028⟩,⟨Z2912,(R Z7043 u82 82),Z2912,Z2912⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5100 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2274 108),(R Z6248 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3115,(R Z7180 u82 82),Z3115,Z3115⟩,(R (R (R Z4154 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1298 26),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2537 113),Z6663,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,(R Z7408 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z364,Z4835,Z364,Z364⟩,⟨(R u100 Z1847 100),(R (R Z5807 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2733 113),Z6865,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3688,(R Z7671 u28 28),Z3688,Z3688⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4988 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z2064,Z6091,Z2064,Z2064⟩,⟨Z2968,Z7081,Z2968,Z2968⟩,(R Z3927 u93 93)⟩,⟨⟨Z964,(R (R (R Z5159 u38 38) u78 78) u102 102),Z964,Z964⟩,⟨Z2338,(R Z6371 u88 88),Z2338,Z2338⟩,⟨Z3198,(R (R Z7208 u82 82) u88 88),Z3198,Z3198⟩,(R (R Z4217 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4356,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5191 u78 78) u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),Z6535,(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R Z7253 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z188 u76 76),Z4696,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u96 Z1427 96),Z5628,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2593 u82 82),(R Z6736 u28 28),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3545,(R (R Z7511 u28 28) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z411 1),(R Z4883 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1892 u38 38),Z5863,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6914 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3760,Z7829,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5039 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2128,Z6155,Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z7108 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4480 u38 38) u93 93) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,(R (R Z5282 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2469,Z6572,Z2469,Z2469⟩,⟨Z3320,(R Z7291 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z249,(R (R Z4750 u76 76) u126 126),Z249,Z249⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5678 u38 38) u93 93) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6766,Z2647,Z2647⟩,⟨Z3593,(R Z7543 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4904 u76 76) u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1989,(R Z5983 u28 28),Z1989,Z1989⟩,⟨Z2884,(R Z6975 u28 28),Z2884,Z2884⟩,Z3813⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5069 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2189,(R Z6203 u82 82),Z2189,Z2189⟩,⟨(R (R Z3096 u28 28) u44 44),Z7157,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4597 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1205 u22 22),(R Z5431 u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2525 113),Z6623,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z7356,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z334 79),Z4780,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1783,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1783,Z1783⟩,⟨Z2691,Z6808,Z2691,Z2691⟩,⟨Z3651,Z7617,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z531 15),(R Z4934 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2039,Z6031,Z2039,Z2039⟩,⟨(R u113 Z2940 113),(R Z7047 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5120 u78 78) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2300,Z6272,Z2300,Z2300⟩,⟨Z3124,(R Z7187 u82 82),Z3124,Z3124⟩,(R (R Z4164 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4636,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1341,Z1341⟩,⟨(R u49 Z2542 49),Z6695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R Z7424 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z372,(R (R Z4842 u93 93) u106 106),Z372,Z372⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5812 u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2744 113),Z6878,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3694,(R Z7687 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4998 u76 76) u93 93),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z2074 100),Z6108,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2979,(R Z7086 u88 88),Z2979,Z2979⟩,(R Z3978 u78 78)⟩,⟨⟨Z969,(R (R (R Z5163 u38 38) u78 78) u102 102),Z969,Z969⟩,⟨Z2344,(R Z6387 u88 88),Z2344,Z2344⟩,⟨(R Z3203 u30 30),(R (R Z7214 u82 82) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4436 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R Z5221 u126 126),Z1038,Z1038⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),Z6543,(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3267 63),(R Z7261 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4718 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1467,Z5640,Z1467,Z1467⟩,⟨(R u49 Z2597 49),Z6745,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,(R Z7525 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4888 u106 106) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1897,(R Z5872 u126 126),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6931,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3764,Z7841,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5050 u76 76) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2134 u106 106),Z6163,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7117 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4498 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1168,Z5288,Z1168,Z1168⟩,⟨Z2478,Z6587,Z2478,Z2478⟩,⟨Z3326,(R Z7310 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4756 u78 78) u93 93),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5690 u93 93) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),Z6775,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3620,(R Z7549 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4913 u76 76) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z2003,Z5999,Z2003,Z2003⟩,⟨Z2897,Z7000,Z2897,Z2897⟩,Z3830⟩,⟨⟨(R u15 Z762 15),(R Z5089 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2212 u44 44),(R Z6212 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),Z7167,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R (R Z4119 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4604 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1277,Z5439,Z1277,Z1277⟩,⟨(R u113 Z2529 113),Z6632,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z7374,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4804 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6819 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,(R Z7643 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6047 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),(R Z7052 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩,⟨⟨Z917,(R (R Z5126 u78 78) u126 126),Z917,Z917⟩,⟨Z2304,Z6311,Z2304,Z2304⟩,⟨(R u63 Z3138 63),(R Z7194 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨Z146,(R Z4652 u106 106),Z146,Z146⟩,⟨Z1369,Z5503,Z1369,Z1369⟩,⟨(R u49 Z2546 49),Z6707,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7491 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z378,(R (R Z4848 u93 93) u126 126),Z378,Z378⟩,⟨(R u100 Z1856 100),(R (R (R Z5816 u38 38) u102 102) u126 126),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2774 u38 38),(R Z6884 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3703,Z7750,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2986,(R Z7091 u88 88),Z2986,Z2986⟩,Z4000⟩,⟨⟨Z974,(R (R Z5171 u78 78) u126 126),Z974,Z974⟩,⟨Z2349,(R Z6399 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R Z7220 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z5249 u38 38) u93 93) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6555,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7274 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4734 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5649 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6751 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3570,(R Z7530 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z441 65),Z4894,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1919 u102 102),Z5930,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6949 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩,⟨⟨(R u79 Z742 79),(R Z5054 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2143,(R Z6172 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7131,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4508 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5296 u106 106),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2504,Z6599,Z2504,Z2504⟩,⟨Z3357,(R Z7317 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z300,(R Z4763 u78 78),Z300,Z300⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5706 u93 93) u126 126),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2678,(R Z6793 u88 88),Z2678,Z2678⟩,⟨Z3637,(R Z7561 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R (R Z4918 u76 76) u78 78),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨(R Z2908 u88 88),Z7033,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3858⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5096 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 Z2219 108),(R Z6224 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3111 108),(R (R Z7174 u82 82) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4612 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1286 u90 90) u93 93),(R (R (R Z5445 u38 38) u93 93) u102 102),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨(R u113 Z2533 113),Z6647,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z7393,Z3437,Z3437⟩⟩,⟨⟨Z353,(R (R Z4829 u38 38) u102 102),Z353,Z353⟩,⟨Z1808,(R (R Z5803 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6826 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3682,(R Z7651 u28 28),Z3682,Z3682⟩⟩,⟨⟨(R Z587 u44 44),(R Z4964 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6071,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),Z7062,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩,⟨⟨Z941,(R (R Z5136 u78 78) u93 93),Z941,Z941⟩,⟨Z2327,Z6343,Z2327,Z2327⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R (R Z7203 u28 28) u82 82) u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R (R Z4186 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4668 u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1376,(R Z5508 u126 126),Z1376,Z1376⟩,⟨(R u49 Z2550 49),(R Z6719 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7500 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z392,(R (R Z4873 u38 38) u102 102),Z392,Z392⟩,⟨(R u100 Z1860 100),Z5833,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6893,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3722,Z7758,Z3722,Z3722⟩⟩,⟨⟨Z689,(R (R (R Z5025 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨Z2096,Z6135,Z2096,Z2096⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7095 u28 28),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4018⟩,⟨⟨Z982,(R (R Z5176 u78 78) u106 106),Z982,Z982⟩,⟨Z2355,Z6423,Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R (R Z7231 u28 28) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4250 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4340,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,(R (R Z5186 u78 78) u126 126),Z1005,Z1005⟩,⟨Z2367,(R Z6480 u28 28),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z7249 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u100 Z180 100),Z4684,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1392 u95 95),(R (R Z5622 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2572 113),Z6732,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,(R (R Z7508 u28 28) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z404 u88 88),Z4878,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u100 Z1867 100),(R Z5848 u106 106),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u63 Z2811 63),(R Z6904 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3756,Z7781,Z3756,Z3756⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5035 u76 76) u126 126),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2109,Z6144,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z7104,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4466 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z5278 u38 38) u102 102) u106 106),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6567,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7287 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z238 65),(R Z4747 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R (R (R Z5673 u38 38) u93 93) u102 102) u106 106),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2635 113),(R Z6761 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R Z7538 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z452 65),Z4901,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1978,(R Z5963 u82 82),Z1978,Z1978⟩,⟨Z2875,Z6967,Z2875,Z2875⟩,Z3800⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5064 u38 38) u78 78) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2154,(R Z6196 u82 82),Z2154,Z2154⟩,⟨(R Z3093 u28 28),Z7151,(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z5310,Z1192,Z1192⟩,⟨(R u49 Z2518 49),Z6615,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7334 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z320 15),(R Z4772 u93 93),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5792 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2686,(R Z6803 u88 88),Z2686,Z2686⟩,⟨Z3645,Z7596,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2029,Z6024,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z7044 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5101 u78 78) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6255,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3116 108),(R Z7181 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R (R Z4156 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4624 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1308 26),(R (R Z5477 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2538 113),Z6667,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7410 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z365,Z4836,Z365,Z365⟩,⟨(R u100 Z1848 100),(R (R Z5808 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2738 113),Z6866,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3689,(R Z7672 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z618,(R Z4989 u76 76),Z618,Z618⟩,⟨Z2065,Z6095,Z2065,Z2065⟩,⟨(R u26 Z2969 26),(R Z7082 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3959⟩,⟨⟨Z965,(R (R (R Z5160 u38 38) u78 78) u102 102),Z965,Z965⟩,⟨Z2339,(R Z6375 u88 88),Z2339,Z2339⟩,⟨(R Z3199 u30 30),(R (R Z7211 u82 82) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R (R Z4218 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4360,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1021 u88 88),(R (R Z5192 u78 78) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6536,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7254 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z194,Z4710,Z194,Z194⟩,⟨Z1429,Z5630,Z1429,Z1429⟩,⟨Z2594,Z6738,Z2594,Z2594⟩,⟨Z3546,(R Z7522 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z415 1),(R Z4884 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1893 u38 38),Z5864,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6916 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3761,Z7831,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5040 u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2130 u106 106),Z6156,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z7111 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4482 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,(R (R Z5283 u38 38) u102 102),Z1153,Z1153⟩,⟨(R Z2475 u44 44),Z6575,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3321,(R Z7292 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z258,(R Z4751 u78 78),Z258,Z258⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5679 u38 38) u93 93) u102 102) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z6767 u28 28),Z2665,Z2665⟩,⟨Z3595,(R Z7545 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4906 u76 76) u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1990,Z5991,Z1990,Z1990⟩,⟨Z2886,(R Z6979 u28 28),Z2886,Z2886⟩,Z3816⟩,⟨⟨Z758,(R Z5070 u78 78),Z758,Z758⟩,⟨Z2203,(R Z6204 u82 82),Z2203,Z2203⟩,⟨(R (R Z3097 u28 28) u44 44),Z7159,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4598 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5434 u38 38) u102 102),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u113 Z2526 113),Z6624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,Z7359,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z335 79),Z4781,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2692 100),Z6811,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3661,Z7622,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4936 u76 76) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2040,Z6032,Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R Z7049 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5123 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2301,Z6280,Z2301,Z2301⟩,⟨(R u63 Z3125 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4638,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1362 u28 28),Z5484,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2543 49),Z6696,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7431 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z374,(R Z4845 u93 93),Z374,Z374⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2745 113),Z6879,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,Z7740,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4999 u76 76) u93 93),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z2075 100),Z6112,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u26 Z2980 26),(R Z7087 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3982⟩,⟨⟨Z970,(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),Z970,Z970⟩,⟨Z2345,(R Z6388 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z7217 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4226 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R (R Z5238 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2401,Z6544,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7264 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4720 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1469 u30 30),Z5641,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3564,(R Z7527 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z434 65),Z4890,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1911,Z5882,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z6934 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩,⟨⟨(R u15 Z737 15),(R Z5051 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z7128,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4074 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4500 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1174,Z5289,Z1174,Z1174⟩,⟨(R Z2479 u44 44),Z6588,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,(R Z7312 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5694 u93 93),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z6776,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3632,(R Z7550 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4915 u76 76) u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z2007,Z6000,Z2007,Z2007⟩,⟨Z2899,Z7018,Z2899,Z2899⟩,Z3831⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2214 u44 44),(R Z6219 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z7169,Z3106,Z3106⟩,(R (R Z4120 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4606 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5440,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u113 Z2530 113),Z6639,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,Z7379,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z344 79),Z4809,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1791,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R Z6820 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,(R Z7645 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z557 79),(R Z4958 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6063,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R Z7054 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨Z922,(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),Z922,Z922⟩,⟨Z2312,Z6312,Z2312,Z2312⟩,⟨(R u63 Z3140 63),(R Z7196 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4656 u106 106),Z158,Z158⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R u49 Z2547 49),Z6708,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z7494 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z380,(R (R Z4868 u38 38) u102 102),Z380,Z380⟩,⟨(R u100 Z1857 100),(R Z5819 u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6887 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3706,Z7752,Z3706,Z3706⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2084,(R Z6123 u28 28),Z2084,Z2084⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7092 u88 88),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R Z4002 u93 93)⟩,⟨⟨Z976,(R (R Z5172 u78 78) u106 106),Z976,Z976⟩,⟨Z2351,(R Z6403 u28 28),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z7224 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5251 u93 93) u106 106),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6556,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7275 u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4738 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5650,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6752 u28 28) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7532 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z446 65),(R Z4897 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1920 u102 102),Z5938,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6952 u88 88),Z2855,Z2855⟩,Z3774⟩,⟨⟨(R u79 Z743 79),(R (R Z5055 u76 76) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2144,(R (R Z6177 u82 82) u88 88),Z2144,Z2144⟩,⟨Z3068,Z7133,Z3068,Z3068⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4510 u93 93) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5297 u106 106) u126 126),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R Z7318 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z308 15),(R Z4764 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5707 u93 93) u126 126),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2679 100),(R (R Z6794 u28 28) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3639,(R Z7563 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4919 u76 76) u78 78),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z2024,Z6015,Z2024,Z2024⟩,⟨(R Z2909 u88 88),(R Z7037 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3860⟩,⟨⟨(R u79 Z793 79),(R Z5097 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2229,(R Z6227 u82 82),Z2229,Z2229⟩,⟨Z3112,(R Z7175 u82 82),Z3112,Z3112⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4614 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1287 u93 93),(R Z5450 u93 93),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2534 113),Z6652,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3445,(R (R Z7399 u28 28) u88 88),Z3445,Z3445⟩⟩,⟨⟨Z354,(R Z4831 u106 106),Z354,Z354⟩,⟨Z1817,(R (R Z5804 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6828 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3683,(R Z7657 u28 28),Z3683,Z3683⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4965 u76 76) u126 126),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u100 Z2061 100),Z6075,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2961,Z7067,Z2961,Z2961⟩,Z3885⟩,⟨⟨Z948,(R (R (R Z5137 u78 78) u93 93) u126 126),Z948,Z948⟩,⟨Z2329,(R (R Z6355 u28 28) u88 88),Z2329,Z2329⟩,⟨Z3183,(R (R Z7205 u82 82) u88 88),Z3183,Z3183⟩,(R (R Z4188 u78 78) u126 126)⟩⟩,⟨⟨⟨Z173,(R (R Z4672 u106 106) u126 126),Z173,Z173⟩,⟨Z1382,(R (R (R Z5589 u38 38) u93 93) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2551 49),Z6721,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,(R (R Z7502 u28 28) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z394,(R (R Z4874 u38 38) u102 102),Z394,Z394⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5835,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u86 Z2783 86),Z6895,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3741,Z7764,Z3741,Z3741⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2104,Z6136,Z2104,Z2104⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z7097,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,(R Z4024 u106 106)⟩,⟨⟨Z983,(R Z5178 u78 78),Z983,Z983⟩,⟨Z2358,Z6436,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z7235 u28 28) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4252 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4344 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,(R Z5187 u78 78),Z1016,Z1016⟩,⟨(R Z2369 u38 38),(R Z6483 u28 28),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3255 127),(R Z7250 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u100 Z183 100),Z4688,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1393 u95 95),(R (R Z5623 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2573 113),(R Z6734 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R (R Z7509 u28 28) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R Z405 u88 88),Z4879,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1871,(R (R Z5851 u106 106) u126 126),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6907 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,Z7791,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5037 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2121,Z6147,Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z7105,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4468 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5279 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2454,Z6568,Z2454,Z2454⟩,⟨Z3318,(R Z7288 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z239 65),(R Z4748 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1659,(R (R (R Z5676 u38 38) u93 93) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2636 113),(R Z6763 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z7539 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z455,(R Z4902 u126 126),Z455,Z455⟩,⟨Z1983,Z5972,Z1983,Z1983⟩,⟨Z2878,Z6970,Z2878,Z2878⟩,Z3810⟩,⟨⟨(R u79 Z751 79),(R (R Z5066 u78 78) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2155,(R Z6199 u82 82),Z2155,Z2155⟩,⟨(R (R Z3094 u28 28) u44 44),Z7152,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R Z5311 u126 126),Z1201,Z1201⟩,⟨(R u49 Z2520 49),Z6616,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3380,(R Z7336 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4775 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1765,(R (R Z5793 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u100 Z2689 100),(R Z6804 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3647,Z7604,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z519 15),(R Z4929 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2030,Z6027,Z2030,Z2030⟩,⟨(R u49 Z2921 49),(R Z7045 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6256,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3117 108),(R Z7184 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4628,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R Z5478 u38 38) u102 102),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2540 113),Z6672,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7416,Z3458,Z3458⟩⟩,⟨⟨Z366,(R Z4837 u126 126),Z366,Z366⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2739 113),Z6868,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3690,(R Z7677 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4990 u76 76) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2066,(R Z6103 u82 82),Z2066,Z2066⟩,⟨Z2977,(R (R Z7083 u28 28) u88 88),Z2977,Z2977⟩,(R Z3974 u76 76)⟩,⟨⟨Z966,(R (R (R Z5161 u38 38) u78 78) u102 102),Z966,Z966⟩,⟨Z2342,(R Z6379 u88 88),Z2342,Z2342⟩,⟨(R Z3200 u30 30),(R (R Z7212 u82 82) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R Z4219 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4424 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5210 u93 93),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6539,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3265 63),(R Z7255 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4712,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1438 96),(R Z5634 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2595 49),Z6742,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3547,(R Z7523 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z421 1),(R Z4885 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1894 u38 38),Z5869,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6920 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3762,Z7832,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5041 u76 76) u106 106) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2131 u106 106),Z6159,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7112 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4488 u93 93) u106 106),Z35,Z35⟩,⟨Z1154,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1154,Z1154⟩,⟨(R Z2476 u44 44),Z6579,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,(R Z7307 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z269 u38 38),(R Z4753 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5683 u93 93),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z6769,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,(R Z7546 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z472,(R (R Z4908 u76 76) u78 78),Z472,Z472⟩,⟨Z2001,Z5992,Z2001,Z2001⟩,⟨Z2888,(R Z6981 u28 28),Z2888,Z2888⟩,Z3823⟩,⟨⟨(R u15 Z759 15),(R Z5071 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2204,(R Z6207 u82 82),Z2204,Z2204⟩,⟨Z3099,Z7160,Z3099,Z3099⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4600 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5436 u106 106),Z1235,Z1235⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z340 79),Z4782,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2693 100),Z6815,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3663,Z7631,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z551 79),(R Z4953 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2050,(R Z6035 u82 82),Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R Z7050 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2302,Z6292,Z2302,Z2302⟩,⟨(R u63 Z3127 63),(R Z7189 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4173 u78 78)⟩⟩,⟨⟨⟨Z139,Z4644,Z139,Z139⟩,⟨(R Z1364 u28 28),(R Z5490 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2544 49),Z6700,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7449,Z3467,Z3467⟩⟩,⟨⟨Z375,(R Z4846 u93 93),Z375,Z375⟩,⟨(R u100 Z1854 100),(R (R Z5814 u38 38) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,Z6880,Z2753,Z2753⟩,⟨Z3699,Z7747,Z3699,Z3699⟩⟩,⟨⟨Z643,(R (R Z5000 u76 76) u93 93),Z643,Z643⟩,⟨Z2076,(R Z6115 u88 88),Z2076,Z2076⟩,⟨(R u26 Z2981 26),(R Z7088 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3992⟩,⟨⟨Z971,(R Z5166 u78 78),Z971,Z971⟩,⟨Z2347,(R Z6391 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z7218 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4228 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4444 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),Z5243,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6547,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7269 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4732 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1470 u30 30),Z5643,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2610 49),(R Z6748 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,(R Z7528 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z437 65),Z4891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1912,Z5914,Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R Z6946 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩,⟨⟨(R u15 Z739 15),(R Z5052 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2141,Z6167,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z7129,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4076 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4502 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5294 u106 106),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2491 108),Z6591,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3352,(R Z7313 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u86 Z285 86),(R Z4760 u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5702 u93 93),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z6778,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3633,(R Z7551 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4916 u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z2013,Z6003,Z2013,Z2013⟩,⟨Z2906,Z7021,Z2906,Z2906⟩,Z3847⟩,⟨⟨(R u15 Z765 15),(R Z5094 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2217 108),(R Z6220 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),Z7171,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4608 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1283 u90 90) u93 93),Z5441,(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨(R u113 Z2531 113),Z6640,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7380,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z346 79),Z4811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u100 Z1796 100),(R (R (R (R Z5801 u38 38) u102 102) u106 106) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2712 49),(R Z6822 u28 28),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3670,(R Z7646 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z562 u76 76),(R Z4960 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z2054 u38 38),Z6067,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2955 113),Z7055,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨Z935,(R (R Z5134 u78 78) u93 93),Z935,Z935⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z7201 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4658 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1371,(R Z5505 u126 126),Z1371,Z1371⟩,⟨(R u49 Z2548 49),Z6713,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z7498 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z383,(R (R (R Z4869 u38 38) u102 102) u106 106),Z383,Z383⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5824,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6888,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3716,Z7753,Z3716,Z3716⟩⟩,⟨⟨Z680,(R (R (R Z5023 u38 38) u76 76) u102 102),Z680,Z680⟩,⟨Z2089,Z6131,Z2089,Z2089⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7093 u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨Z977,(R (R Z5173 u78 78) u106 106),Z977,Z977⟩,⟨Z2352,Z6411,Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z7225 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5254 u93 93),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7277 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4739 u76 76) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5651 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6754 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,(R Z7535 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z447 65),Z4898,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1922 u102 102),Z5955,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R Z6955 u88 88),Z2859,Z2859⟩,Z3793⟩,⟨⟨(R u79 Z744 79),(R (R Z5056 u76 76) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2145,(R (R Z6179 u82 82) u88 88),Z2145,Z2145⟩,⟨Z3071,Z7135,Z3071,Z3071⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4512 u93 93) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1181 u95 95),Z5307,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u49 Z2510 49),Z6603,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R Z7319 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z309 15),(R Z4765 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2680,(R Z6796 u88 88),Z2680,Z2680⟩,⟨Z3641,(R Z7564 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z4920 u76 76) u78 78) u126 126),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z2025,Z6016,Z2025,Z2025⟩,⟨(R Z2910 u88 88),(R Z7038 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3861⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5098 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2241,(R Z6231 u82 82),Z2241,Z2241⟩,⟨(R u108 Z3113 108),(R (R Z7176 u28 28) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R (R Z4142 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4616 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1296 26),(R Z5452 u93 93),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2535 113),Z6659,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z7404 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z356,Z4832,Z356,Z356⟩,⟨(R u100 Z1845 100),(R (R Z5805 u38 38) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2731 113),Z6842,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3684,(R Z7669 u28 28),Z3684,Z3684⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u100 Z2062 100),Z6087,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2965,Z7069,Z2965,Z2965⟩,Z3886⟩,⟨⟨Z952,(R (R (R Z5157 u38 38) u78 78) u102 102),Z952,Z952⟩,⟨Z2330,(R Z6363 u88 88),Z2330,Z2330⟩,⟨Z3189,(R (R Z7206 u82 82) u88 88),Z3189,Z3189⟩,(R Z4206 u93 93)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4676,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1388 u95 95),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2568 113),Z6727,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3505,(R (R Z7503 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4875 u38 38) u102 102) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5837 u126 126),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u86 Z2792 86),Z6900,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3742,Z7765,Z3742,Z3742⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2105,Z6139,Z2105,Z2105⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z7098,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,Z4028⟩,⟨⟨Z986,(R Z5179 u78 78),Z986,Z986⟩,⟨Z2360,(R Z6455 u28 28),Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R (R Z7236 u28 28) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4354,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5190 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2370 u38 38),(R Z6484 u28 28),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3257 127),(R Z7251 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4692 u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u96 Z1425 96),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2575 113),Z6735,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R (R Z7510 u28 28) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z406,Z4881,Z406,Z406⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6913 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7819,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5038 u76 76) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z7106,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4050 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4478 u38 38) u93 93) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R (R Z5281 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2468,Z6571,Z2468,Z2468⟩,⟨Z3319,(R Z7290 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z247,(R Z4749 u76 76),Z247,Z247⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5677 u38 38) u93 93) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6765 u88 88),Z2645,Z2645⟩,⟨Z3591,(R Z7542 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z459,(R Z4903 u126 126),Z459,Z459⟩,⟨Z1984,(R Z5975 u88 88),Z1984,Z1984⟩,⟨Z2883,(R Z6972 u28 28),Z2883,Z2883⟩,Z3811⟩,⟨⟨(R u79 Z755 79),(R Z5067 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2156,(R Z6200 u82 82),Z2156,Z2156⟩,⟨(R (R Z3095 u28 28) u44 44),Z7154,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5312 u126 126),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u49 Z2524 49),Z6619,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7340 u28 28),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z331 79),Z4776,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1782,(R (R Z5794 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u100 Z2690 100),(R Z6805 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3649,Z7611,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z525 15),(R Z4933 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z2038,Z6028,Z2038,Z2038⟩,⟨(R u49 Z2932 49),(R Z7046 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5119 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z6264,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3119,(R Z7185 u82 82),Z3119,Z3119⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4634,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R Z5479 u38 38) u102 102),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2541,Z6691,Z2541,Z2541⟩,⟨Z3460,Z7422,Z3460,Z3460⟩⟩,⟨⟨Z369,(R (R (R Z4840 u38 38) u93 93) u102 102),Z369,Z369⟩,⟨(R u100 Z1851 100),(R (R Z5811 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2743 113),Z6873,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3691,(R Z7685 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z2073 100),(R Z6104 u82 82),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u26 Z2978 26),(R Z7085 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z3976 u76 76)⟩,⟨⟨Z967,(R (R (R Z5162 u38 38) u78 78) u102 102),Z967,Z967⟩,⟨Z2343,(R Z6380 u88 88),Z2343,Z2343⟩,⟨(R Z3201 u30 30),(R (R Z7213 u82 82) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R Z4220 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4434 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5213 u38 38) u102 102),Z1023,Z1023⟩,⟨(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),Z6540,(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3266 63),(R Z7256 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4714,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5639,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2596 49),Z6744,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3550,(R Z7524 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z424 1),(R Z4887 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1896 u38 38),(R Z5870 u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6929,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3763,Z7839,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z734 15),(R Z5047 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2133 u106 106),Z6160,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7114 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4492 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R Z5285 u106 106),Z1155,Z1155⟩,⟨(R Z2477 u44 44),Z6580,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,(R (R Z7308 u28 28) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4755 u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5685 u93 93),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,Z6772,Z2669,Z2669⟩,⟨Z3613,(R Z7548 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z473 26),(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z2002,Z5995,Z2002,Z2002⟩,⟨Z2896,Z6995,Z2896,Z2896⟩,Z3829⟩,⟨⟨(R u15 Z760 15),(R (R Z5072 u78 78) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2210 u44 44),(R Z6211 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3100 108),Z7162,(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R (R Z4117 u76 76) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z4602 u38 38) u102 102),Z88,Z88⟩,⟨(R u26 Z1236 26),Z5437,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2528 113),Z6631,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7366,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z341 79),(R Z4783 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2695,Z6817,Z2695,Z2695⟩,⟨Z3665,Z7632,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4954 u76 76) u93 93),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6040,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z7051 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩,⟨⟨(R Z887 u22 22),(R Z5125 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2303,(R Z6295 u88 88),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R Z7192 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4175 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4648 u126 126),Z141,Z141⟩,⟨(R Z1366 u28 28),Z5499,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2545 49),Z6703,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7452,Z3488,Z3488⟩⟩,⟨⟨Z377,(R Z4847 u93 93),Z377,Z377⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2755,Z6882,Z2755,Z2755⟩,⟨Z3701,Z7748,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5001 u76 76) u93 93) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2080 u102 102),(R Z6116 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u26 Z2984 26),(R Z7089 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3998⟩,⟨⟨Z973,(R Z5168 u78 78),Z973,Z973⟩,⟨Z2348,(R Z6395 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R Z7219 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1052 86),Z5244,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6548,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7271 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4733 u76 76) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1471 u30 30),Z5647,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2621 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3569,(R Z7529 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z440 65),(R Z4893 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1918 u102 102),Z5922,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z6947 u28 28) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩,⟨⟨(R u15 Z741 15),(R (R Z5053 u76 76) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2142,Z6168,Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z7130,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4506 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5295 u106 106),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2492 108),Z6595,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3353,(R Z7316 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4761 u78 78) u106 106),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1712,(R Z5705 u93 93),Z1712,Z1712⟩,⟨(R Z2673 u36 36),(R Z6781 u28 28),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3635,(R Z7556 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4917 u76 76) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z2016,Z6007,Z2016,Z2016⟩,⟨(R Z2907 u88 88),Z7026,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),(R (R Z5095 u78 78) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2218 108),(R Z6223 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),Z7172,(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4610 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1285 u90 90),(R Z5442 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2532 113),Z6643,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3436,Z7387,Z3436,Z3436⟩⟩,⟨⟨Z349,(R Z4826 u93 93),Z349,Z349⟩,⟨(R u100 Z1800 100),(R (R Z5802 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2717 49),(R Z6823 u28 28),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3680,(R Z7650 u28 28),Z3680,Z3680⟩⟩,⟨⟨(R Z586 u28 28),(R Z4962 u76 76),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z2055 u36 36),Z6068,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2956 113),Z7058,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩,⟨⟨Z940,(R (R Z5135 u78 78) u93 93),Z940,Z940⟩,⟨Z2326,Z6339,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4660 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1375,(R Z5507 u126 126),Z1375,Z1375⟩,⟨(R u49 Z2549 49),(R Z6714 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7499 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z390,(R (R Z4872 u38 38) u102 102),Z390,Z390⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5828,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6891,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩,⟨⟨Z686,(R (R (R Z5024 u38 38) u76 76) u102 102),Z686,Z686⟩,⟨Z2095,Z6132,Z2095,Z2095⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z7094 u88 88),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z980,(R (R Z5175 u78 78) u106 106),Z980,Z980⟩,⟨Z2354,Z6416,Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z7226 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1112 86),(R Z5255 u93 93),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6563,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7279 u82 82),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5652 u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2633 113),(R Z6757 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7536 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z449 65),Z4899,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1923,Z5959,Z1923,Z1923⟩,⟨Z2871,(R Z6956 u88 88),Z2871,Z2871⟩,Z3794⟩,⟨⟨(R u79 Z746 79),(R Z5058 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2146,(R (R Z6187 u28 28) u82 82),Z2146,Z2146⟩,⟨Z3073,Z7136,Z3073,Z3073⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4590 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1188,Z5308,Z1188,Z1188⟩,⟨(R u49 Z2511 49),Z6604,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3373,Z7331,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z315 15),(R Z4766 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1736 u36 36),(R (R Z5790 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6799 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3642,(R Z7565 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R Z4922 u76 76),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z2027,Z6019,Z2027,Z2027⟩,⟨(R Z2911 u88 88),(R (R Z7039 u82 82) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3863⟩,⟨⟨Z811,(R Z5099 u78 78),Z811,Z811⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6244,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3114 108),(R Z7178 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4144 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4618 u38 38) u102 102) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1297 26),(R (R Z5453 u93 93) u126 126),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2536 113),Z6660,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7407 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z359,Z4834,Z359,Z359⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2732 113),Z6847,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3686,(R Z7670 u28 28),Z3686,Z3686⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4987 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u100 Z2063 100),Z6088,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2966,Z7072,Z2966,Z2966⟩,(R Z3903 u78 78)⟩,⟨⟨Z960,(R (R (R (R Z5158 u38 38) u78 78) u102 102) u106 106),Z960,Z960⟩,⟨Z2331,(R Z6367 u88 88),Z2331,Z2331⟩,⟨Z3194,(R (R Z7207 u82 82) u88 88),Z3194,Z3194⟩,(R Z4208 u93 93)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4678,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1389 u95 95),(R (R Z5619 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2569 113),Z6730,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,(R (R Z7504 u28 28) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z401,(R Z4876 u106 106),Z401,Z401⟩,⟨(R u100 Z1863 100),(R Z5838 u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6901 u82 82),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3745,Z7766,Z3745,Z3745⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2107,Z6140,Z2107,Z2107⟩,⟨Z3018,Z7100,Z3018,Z3018⟩,Z4034⟩,⟨⟨Z989,(R Z5183 u78 78),Z989,Z989⟩,⟨Z2361,(R Z6459 u28 28),Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R (R Z7237 u28 28) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22896 ok22896)
