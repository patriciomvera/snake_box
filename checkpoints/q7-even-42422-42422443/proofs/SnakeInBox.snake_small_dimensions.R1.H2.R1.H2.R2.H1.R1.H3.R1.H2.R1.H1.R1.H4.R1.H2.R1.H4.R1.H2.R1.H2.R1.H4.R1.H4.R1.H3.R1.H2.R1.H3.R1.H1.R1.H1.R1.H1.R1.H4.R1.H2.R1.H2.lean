import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s20630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726765027356) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 9298023806540972556346) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980293) (lf 9002758786880050085908) (lf 13758980293) (lf 13758980293)) (lf 113643491687329514818043960)) (node (node (lf 1138699) (lf 13422133272) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 891817738707189768) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626206978123) (lf 765703203097755686) (lf 67626206978123) (lf 67626206978123)) (lf 1958079)) (node (node (lf 10182836931262867980292) (lf 138548935098396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279021593) (lf 1098983323579875366) (lf 66524279021593) (lf 66524279021593)) (lf 7852597349) (lf 3162419)) (node (node (lf 86441664369572614215221262) (lf 12482723884) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 1098993770618060882) (lf 680003) (lf 680003)) (lf 16040943823) (lf 3277149))) (node (node (node (lf 1204363) (lf 864793393975787578) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 13691846732) (lf 33538124898341) (lf 33538124898341)) (node (lf 130855776895118) (lf 9002839851673342902292) (lf 130855776895118) (lf 130855776895118)) (lf 8389615707)) (node (node (lf 13758505093) (lf 12482723864) (lf 13758505093) (lf 13758505093)) (node (lf 99517816152213) (lf 860288693830090772) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 93465468174378) (lf 1810525) (lf 1810525)) (lf 17248952513)) (node (node (lf 12282159239) (lf 927840484519739432) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 860288695843356722) (lf 138001260109979) (lf 138001260109979)) (lf 7047274535) (lf 3309885)) (node (node (lf 4362346521) (lf 16107044908) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 738665109706276872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16846332147) (lf 3506545))) (node (node (node (lf 1220741) (lf 131954818441328) (lf 1220741) (lf 1220741)) (node (lf 12953444497) (lf 138552156323916) (lf 12953444497) (lf 12953444497)) (node (lf 133605361377491) (lf 6789149506826970382372) (lf 133605361377491) (lf 133605361377491)) (lf 14020102025499227619420)) (node (node (lf 9731956871) (lf 16912449560) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 860288694903832612) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 107759119401020) (lf 16980353181) (lf 16980353181)) (lf 3277077)) (node (node (lf 10537361547) (lf 112163608428584) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 111057050353724) (lf 68723839311925) (lf 68723839311925)) (lf 13282196226605860044840) (lf 3211591)) (node (node (lf 1351717) (lf 136351119769646) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 7231889363602151653384) (lf 119310502125765) (lf 119310502125765)) (lf 136905641320629) (lf 3375485))) (node (node (node (lf 11208351879) (lf 109960826781712) (lf 11208351879) (lf 11208351879)) (node (lf 133602945179827) (lf 9150566962934502342742) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108004270019068102) (lf 828752498369429540) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007735)) (node (node (lf 3422724115) (lf 100066027552796) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1098983323445657636) (lf 66524279136309) (lf 66524279136309)) (lf 942187) (lf 3309861)) (node (node (lf 121506572230805) (lf 16912449576) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1098986069003329604) (lf 1581247) (lf 1581247)) (lf 16980517069) (lf 3227987)) (node (node (lf 88859811084653856798556166) (lf 1080973873812209716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233316286277107722) (lf 909801898499457032) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7986667575) (lf 10939924496)))) (node (node (node (node (lf 548869) (lf 138549404860456) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 9002776801278559600660) (lf 14832738501) (lf 14832738501)) (lf 136905775554745)) (node (node (lf 1269899) (lf 11677319192) (lf 1269899) (lf 1269899)) (node (lf 64325524332597) (lf 990896930509520904) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 7231952430489609371686) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521)) (node (node (lf 810733704834072708) (lf 13422133288) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 882810541734133802) (lf 136902151184565) (lf 136902151184565)) (lf 7852564517) (lf 3375413)) (node (node (lf 1564833) (lf 112163608428588) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 1098997064119607384) (lf 1728707) (lf 1728707)) (lf 16040714415) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 109964049014848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 963883583377424462) (lf 1433647) (lf 1433647)) (node (lf 5302231057) (lf 945837291111677972) (lf 5302231057) (lf 5302231057)) (lf 16980599027)) (node (node (lf 918820095555354756) (lf 1116998268757737496) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 134702591025317) (lf 882786897200971796) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718491165) (lf 990889780730888242) (lf 68725718491165) (lf 68725718491165)) (lf 3219847)) (node (node (lf 13745439023113) (lf 109963377033256) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 909824987639660594) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16577781959) (lf 3440961)) (node (node (lf 1319069) (lf 1135043453861691436) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 738665112659066888) (lf 118211393167559) (lf 118211393167559)) (lf 16577880243) (lf 3277173))) (node (node (node (lf 13221666949) (lf 13825761358) (lf 13221666949) (lf 13221666949)) (node (lf 12886327440) (lf 136353267253326) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 8117315080136474017828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025498824769596)) (node (node (lf 13892706443) (lf 10469310492) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669463) (lf 891817740586237988) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 1098999263142838332) (lf 778327) (lf 778327)) (lf 3490073)) (node (node (lf 14698111123) (lf 131954818023464) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 891820491177246788) (lf 33538661785629) (lf 33538661785629)) (lf 1958123) (lf 3162443)) (node (node (lf 88255274378863047984037892) (lf 900819993112264756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746303684) (lf 7748434226463977652232) (lf 118760746303684) (lf 118760746303684)) (lf 136905641205941) (lf 3473789))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 111063492976714) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 90166933291044) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974943)) (node (node (lf 10403094675) (lf 9297996768450533867548) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 860288695038050342) (lf 31339772715033) (lf 31339772715033)) (lf 1990885) (lf 3424553)) (node (node (lf 14832345237) (lf 819754091852234796) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 108858631249990) (lf 1581121) (lf 1581121)) (lf 131957100675276) (lf 3359063)) (node (node (lf 819750800901554310) (lf 119858847760436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221707) (lf 6125057704176870785044) (lf 120410282221707) (lf 120410282221707)) (lf 16712130743) (lf 1335320)))) (node (node (node (node (lf 1138821) (lf 13423370284) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 1135017070146060352) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 9002812830075578630164) (lf 1695823) (lf 1695823)) (lf 136905641107641)) (node (node (lf 13624270987) (lf 109963242799128) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 1098983321566609416) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 91266444918822) (lf 121510733373595) (lf 121510733373595)) (lf 17249050873)) (node (node (lf 810733704834072708) (lf 138546786959400) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 909820589593149482) (lf 136351858475188) (lf 136351858475188)) (lf 1876133) (lf 3473719)) (node (node (lf 1237135) (lf 136352864600108) (lf 1237135) (lf 1237135)) (node (lf 11953940561512599404548) (lf 134153237332072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1657395039200723048) (lf 3309929))) (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 16107765872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 184723188580368) (lf 882786897804951572) (lf 184723188580368) (lf 184723188580368)) (lf 16846315739)) (node (node (lf 112160656195716) (lf 13690830872) (lf 112160656195716) (lf 112160656195716)) (node (lf 1098979476296319140) (lf 105013293416468) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492372788972978204) (lf 891813885987225656) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3211529)) (node (node (lf 31338296188937) (lf 864793387331960872) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026781) (lf 882806688410271800) (lf 35738222026781) (lf 35738222026781)) (lf 66528037642343) (lf 3547567)) (node (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 747672308961034248) (lf 118210990497927) (lf 118210990497927)) (lf 2007157) (lf 3375481))) (node (node (node (lf 1543577607) (lf 14631329882) (lf 1543577607) (lf 1543577607)) (node (lf 131954281660560) (lf 131955757547606) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215052822) (lf 7231889378995314442276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719069)) (node (node (lf 7600842263877932630150) (lf 109961632120860) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 945860936114782244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17181671640) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 1080976068271767592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95507501207548606221221916) (lf 945863686705791044) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16040943787) (lf 3342667)) (node (node (lf 125355399856260) (lf 900822192135553076) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760746303624) (lf 882780298319200264) (lf 118760746303624) (lf 118760746303624)) (lf 1135043461982863540) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 98959536488472) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538930286643) (lf 860277697908342792) (lf 33538930286643) (lf 33538930286643)) (node (lf 189121973370904) (lf 9002893903664964468772) (lf 189121973370904) (lf 189121973370904)) (lf 2105591)) (node (node (lf 14161207443) (lf 1080973872201596956) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 891803992060379174) (lf 35737953542169) (lf 35737953542169)) (lf 1990887) (lf 3375405)) (node (node (lf 778273) (lf 12080021548) (lf 778273) (lf 778273)) (node (lf 11806492703664705601568) (lf 990902975072010314) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1957999) (lf 3211609)) (node (node (lf 8486322024707295297670) (lf 900825490804703286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 7231862348601457147924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781943) (lf 864780749122306076)))) (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 131954281152576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 7453313349478921994260) (lf 113813078204559) (lf 113813078204559)) (lf 1121531563521802424)) (node (node (lf 10537279627) (lf 864791188308672536) (lf 10537279627) (lf 10537279627)) (node (lf 93091568025198314593337380) (lf 860278798225293332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990912328639266970) (lf 1098969576328986662) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249018097)) (node (node (lf 5838675991) (lf 837768490630152232) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 990885382885965866) (lf 33539064487979) (lf 33539064487979)) (lf 1892455) (lf 3440955)) (node (node (lf 2214830105) (lf 963882476215304236) (lf 2214830105) (lf 2214830105)) (node (lf 918844288368394372) (lf 9002677715489687502856) (lf 918844288368394372) (lf 918844288368394372)) (lf 7852679251) (lf 3408241))) (node (node (node (lf 1122437) (lf 113263120769102) (lf 1122437) (lf 1122437)) (node (lf 16040452267) (lf 113263388508236) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 9002983966861419020308) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846119099)) (node (node (lf 3154239499) (lf 14362001432) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 860278799299035172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 882806689014251576) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 3959660571) (lf 918839882200645672) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 107764957872188) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642281) (lf 3260741)) (node (node (lf 1351843) (lf 13423198254) (lf 1351843) (lf 1351843)) (node (lf 7896134315035445444742) (lf 747672311913824264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13724918087124272316468) (lf 3506553))) (node (node (node (lf 9597689991) (lf 981902377450422358) (lf 9597689991) (lf 9597689991)) (node (lf 63225878470707) (lf 136354072559706) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441649815) (lf 801730900605157412) (lf 119311441649815) (lf 119311441649815)) (lf 1056891)) (node (node (lf 10805715081) (lf 6862999529118679597084) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 990896932388569124) (lf 1515577) (lf 1515577)) (lf 843877) (lf 3490079)) (node (node (lf 10478164998020239958042) (lf 14362001448) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 532543) (lf 990899676537126980) (lf 532543) (lf 532543)) (lf 16980517099) (lf 3293521)) (node (node (lf 30239724216359) (lf 105565196386356) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174317131) (lf 74773770502152) (lf 58829174317131) (lf 58829174317131)) (lf 2023543) (lf 864780748316999696))) (node (node (node (lf 900799099506311300) (lf 112155286634520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834789) (lf 860288693024784392) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711885001) (lf 990882084955062308) (lf 16711885001) (lf 16711885001)) (lf 2056431)) (node (node (lf 1220629) (lf 113260167282716) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 972868785353195558) (lf 66524279119897) (lf 66524279119897)) (lf 1925283) (lf 3359023)) (node (node (lf 188431) (lf 12214255660) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 1098989367538212938) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175194347) (lf 3342681)) (node (node (lf 31338833174537) (lf 136351656640566) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755211) (lf 6789149498030877360148) (lf 6241755211) (lf 6241755211)) (lf 66528306077785) (lf 13087506460))))) (node (node (node (node (node (lf 90117) (lf 327715) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 13423296570) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980293) (lf 6789167512429386874900) (lf 13758980293) (lf 13758980293)) (lf 113643749955258445145505848)) (node (node (lf 5033287691) (lf 360472) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 909832137216704520) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 6789203551122010554406) (lf 51133398212635) (lf 51133398212635)) (lf 1153058960071049406)) (node (node (lf 10182836931263069331460) (lf 98959536521256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106115288719541) (lf 860285396771553322) (lf 106115288719541) (lf 106115288719541)) (lf 7047258181) (lf 3227955)) (node (node (lf 1319067) (lf 109964048203820) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 1098993765584724050) (lf 1614019) (lf 1614019)) (lf 16040943791) (lf 3293533))) (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (node (lf 1351112876580225060) (lf 963882483865796684) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 130855776862350) (lf 882786895388966932) (lf 130855776862350) (lf 130855776862350)) (lf 8389615675)) (node (node (lf 13758603409) (lf 109964048203800) (lf 13758603409) (lf 13758603409)) (node (lf 134702322573477) (lf 81368088805396) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725718605901) (lf 828760191998033970) (lf 68725718605901) (lf 68725718605901)) (lf 2105537)) (node (node (lf 14429642887) (lf 12080021544) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 105015306321970) (lf 855786745484361882) (lf 855786745484361882)) (lf 6912794663) (lf 3350935)) (node (node (lf 4362346513) (lf 16643981356) (lf 4362346513) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 7231862342004387381256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16443662547) (lf 3539313))) (node (node (node (lf 1351813) (lf 138551888207996) (lf 1351813) (lf 1351813)) (node (lf 16174817455) (lf 117661569302606) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970954113218) (lf 747687702123823140) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792889672658288700)) (node (node (lf 11745239183) (lf 810733698323644444) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 105014366797860) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053652125) (lf 1098986069003108412) (lf 139103053652125) (lf 139103053652125)) (lf 3293461)) (node (node (lf 12550643867) (lf 113263120072744) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 115455096930364) (lf 35738221912093) (lf 35738221912093)) (lf 13282196226605860028456) (lf 3227975)) (node (node (lf 29140078370853) (lf 138550143057966) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 7453250292487068925960) (lf 110514274869385) (lf 110514274869385)) (lf 139104664576181) (lf 3391869))) (node (node (node (lf 13355835527) (lf 109960826814480) (lf 13355835527) (lf 13355835527)) (node (lf 102816485367955) (lf 105014367084580) (lf 102816485367955) (lf 102816485367955)) (node (lf 972895731106496662) (lf 9002839860469435924516) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007727)) (node (node (lf 5570207763) (lf 7084387479601361141788) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 1098968476817285156) (lf 35737953558569) (lf 35737953558569)) (lf 106994141370981130044981282) (lf 3326245)) (node (node (lf 14832345243) (lf 837765192095219756) (lf 14832345243) (lf 14832345243)) (node (lf 1564859) (lf 909835982755938374) (lf 1564859) (lf 1564859)) (lf 16980418765) (lf 3277139)) (node (node (lf 88859811120682653817520134) (lf 1135017069340753972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 9002956938666584981512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130803) (lf 13087408144)))) (node (node (node (node (lf 90119) (lf 102259078152236) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 138550948364346) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738501) (lf 6789203541226405904404) (lf 14832738501) (lf 14832738501)) (lf 136905775325369)) (node (node (lf 1400971) (lf 819754091852234776) (lf 1400971) (lf 1400971)) (node (lf 31339638464533) (lf 990866691188293640) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 828753597881057318) (lf 138003542139091) (lf 138003542139091)) (lf 8658034801)) (node (node (lf 85771907383428) (lf 112155286667304) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 882798991828877354) (lf 105565532897460) (lf 105565532897460)) (lf 6778560549) (lf 3359031)) (node (node (lf 1269911) (lf 113263120072748) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 120953259155548) (lf 1613893) (lf 1613893)) (lf 8855513644349823500462) (lf 3342691))) (node (node (node (lf 1089541) (lf 109964250579008) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 981897981886939214) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948817) (lf 990873288056471572) (lf 7583948817) (lf 7583948817)) (lf 16980599019)) (node (node (lf 112159850840196) (lf 1638424) (lf 112159850840196) (lf 112159850840196)) (node (lf 134702591025301) (lf 909808494965243924) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846287716428) (lf 97863514685490) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3285391)) (node (node (lf 18143619751945) (lf 12214255656) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 105015306682418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577781927) (lf 3473729)) (node (node (lf 12953329809) (lf 6715425586424339398702) (lf 12953329809) (lf 12953329809)) (node (lf 127007486189767) (lf 9002749773083725561864) (lf 127007486189767) (lf 127007486189767)) (lf 16846315731) (lf 3309941))) (node (node (node (lf 13221798021) (lf 13826023502) (lf 13221798021) (lf 13221798021)) (node (lf 16107700398) (lf 138552290541646) (lf 16107700398) (lf 16107700398)) (node (lf 1761367) (lf 747687705076613156) (lf 1761367) (lf 1761367)) (lf 16980599029)) (node (node (lf 11745222791) (lf 1134992876326158364) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 891802892548751396) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 134148204068924) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 12550627467) (lf 136352864600104) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 891820484734795844) (lf 68723570810925) (lf 68723570810925)) (lf 2056427) (lf 3195211)) (node (node (lf 88255274414891845003001860) (lf 100067638165556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 972888033719779464) (lf 9002812823478508863496) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104664461493) (lf 3506557))) (node (node (node (lf 1122313) (lf 85764859985944) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 12818645087) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 1098968476816998436) (lf 1777753) (lf 1777753)) (lf 909407)) (node (node (lf 12013707411) (lf 900825489059872796) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 105014501015590) (lf 66524279136297) (lf 66524279136297)) (lf 1876163) (lf 3457321)) (node (node (lf 990879889489084564) (lf 837768490630152236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 1098987168514957382) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 138554573144268) (lf 3424599)) (node (node (lf 1035927981531652258) (lf 131953475846196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 6567779561946705330196) (lf 129207314800843) (lf 129207314800843)) (lf 16577880279) (lf 1597464)))) (node (node (node (node (lf 1204357) (lf 1335340) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 9150503900445091135552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302214727) (lf 828743699323617300) (lf 5302214727) (lf 5302214727)) (lf 141303956054201)) (node (node (lf 11476885643) (lf 918833285130780696) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299813) (lf 1098953083654496264) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139035) (lf 1098969576328626214) (lf 138003542139035) (lf 138003542139035)) (lf 17249050865)) (node (node (lf 98966516703364) (lf 810743593928343592) (lf 98966516703364) (lf 98966516703364)) (node (lf 136352328261814) (lf 945849386612178986) (lf 136352328261814) (lf 136352328261814)) (lf 16443547845) (lf 3506487)) (node (node (lf 1564823) (lf 138551887888428) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 134148204068959) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1974511) (lf 3342697))) (node (node (node (lf 2483200005) (lf 981890282822516800) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 16644636792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184725470298128) (lf 9002893894868871446548) (lf 184725470298128) (lf 184725470298128)) (lf 16846315707)) (node (node (lf 1171471) (lf 1080976068271767576) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 81370840555540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1567320846287601692) (lf 909828284765143096) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3260681)) (node (node (lf 84628054252200188107210772) (lf 109963645501480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 891817741928415288) (lf 68723839311931) (lf 68723839311931)) (lf 66527500754985) (lf 3178821)) (node (node (lf 319523) (lf 100067235512366) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 7231871349203642138632) (lf 127008023109831) (lf 127008023109831)) (lf 68727597867109) (lf 3408249))) (node (node (node (lf 2617319431) (lf 16107724912) (lf 2617319431) (lf 2617319431)) (node (lf 16107700368) (lf 136353804124246) (lf 16107700368) (lf 16107700368)) (node (lf 119311441748167) (lf 765702103586127908) (lf 119311441748167) (lf 119311441748167)) (lf 17249050845)) (node (node (lf 1187857) (lf 10469343260) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 945846088077295652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14765719712) (lf 3522845)) (node (node (lf 1286173) (lf 1117004865827602472) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919687724) (lf 945863680263340100) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16846250187) (lf 3490127)) (node (node (lf 1026919682161262724) (lf 102266661453876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760746287240) (lf 909801896486076424) (lf 118760746287240) (lf 118760746287240)) (lf 1117027414004498612) (lf 3506559))) (node (node (node (lf 9740061028098481635332) (lf 100059182333976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339638579237) (lf 738665112055087112) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384969) (lf 909817291662245924) (lf 14564384969) (lf 14564384969)) (lf 2105583)) (node (node (lf 12013756563) (lf 1117002669220626460) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 909832139229970470) (lf 66524816023605) (lf 66524816023605)) (lf 1892515) (lf 3391789)) (node (node (lf 221207) (lf 963869282075574316) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 111063493050442) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211023) (lf 3227993)) (node (node (lf 31338833174565) (lf 105565330604086) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058123378647646346) (lf 7453223277486374420500) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577650871) (lf 109962102800412)))) (node (node (node (node (lf 1204359) (lf 837768497676632116) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 136352327729216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 7969822183543728963604) (lf 131405532717199) (lf 131405532717199)) (lf 1153058410315055288)) (node (node (lf 13758505099) (lf 109963377033240) (lf 13758505099) (lf 13758505099)) (node (lf 101716973740197) (lf 860280997248581652) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820241050) (lf 828755793951522858) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105593)) (node (node (lf 5838921751) (lf 864790088797028392) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 105014769811498) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449944167) (lf 3473723)) (node (node (lf 2214830097) (lf 13825065004) (lf 2214830097) (lf 2214830097)) (node (lf 1026930679425286276) (lf 6125057697579801018376) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7852679219) (lf 3441009))) (node (node (node (lf 10000343173) (lf 1638563) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 117661435084876) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 9003001981259928535060) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9298289549712696230074)) (node (node (lf 3154239495) (lf 14630469656) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 860280998322323492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 1098979471933636664) (lf 139103053766813) (lf 139103053766813)) (lf 3457297)) (node (node (lf 6107144219) (lf 12885426216) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 107758515421244) (lf 68723570860061) (lf 68723570860061)) (lf 13282196226605860044900) (lf 3293509)) (node (node (lf 1368227) (lf 113261375242286) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 9002758780282980319240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13724936101522781798452) (lf 3539321))) (node (node (node (lf 10134560903) (lf 981902379597906006) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 136355548954736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415255) (lf 9002812838871671652388) (lf 135804250415255) (lf 135804250415255)) (lf 1056887)) (node (node (lf 1187977) (lf 7084360458003596869660) (lf 1187977) (lf 1187977)) (node (lf 35737953558581) (lf 990882084351082532) (lf 35737953558581) (lf 35737953558581)) (lf 942181) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 14630469672) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516155) (lf 107764958167108) (lf 516155) (lf 516155)) (lf 16175161549) (lf 3342673)) (node (node (lf 30239724199943) (lf 9150449850652492824628) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385855918146) (lf 1098953083654209544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8121147495) (lf 109962102702096))) (node (node (node (lf 900799099506311300) (lf 327704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834773) (lf 105012487749640) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354006221000) (lf 1098968476817358884) (lf 136354006221000) (lf 136354006221000)) (lf 2056383)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 990896932522786854) (lf 35737953443865) (lf 35737953443865)) (lf 1990819) (lf 3408175)) (node (node (lf 778263) (lf 963870381587218476) (lf 778263) (lf 778263)) (node (lf 565315) (lf 990907373118521426) (lf 565315) (lf 565315)) (lf 16175194343) (lf 3359067)) (node (node (lf 57728185999399) (lf 138550679928886) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 747678906030800916) (lf 51132458688581) (lf 51132458688581)) (lf 66528306077753) (lf 981874339434151964))))) (node (node (node (node (node (lf 155653) (lf 1335336) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 1135017069743407162) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738507) (lf 765693304540315668) (lf 14832738507) (lf 14832738507)) (lf 113643749955257345633878072)) (node (node (lf 5033517067) (lf 136347495268376) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286629) (lf 909801897895477256) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626072694811) (lf 801731997163995174) (lf 67626072694811) (lf 67626072694811)) (lf 8658067577)) (node (node (lf 99516339626131) (lf 102258474057768) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 860288695306485802) (lf 136901614297269) (lf 136901614297269)) (lf 7047258149) (lf 3309875)) (node (node (lf 1319063) (lf 12885426220) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 990910671653404760) (lf 1630403) (lf 1630403)) (lf 16040911055) (lf 3318163))) (node (node (node (lf 1597579) (lf 981886984287633466) (lf 1597579) (lf 1597579)) (node (lf 164930771066922) (lf 981896882375311436) (lf 164930771066922) (lf 164930771066922)) (node (lf 1071970524325265550) (lf 891794094777925652) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8255266907)) (node (node (lf 13758603397) (lf 918839882200645656) (lf 13758603397) (lf 13758603397)) (node (lf 134702322573461) (lf 105013293056020) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398229021) (lf 828760194950823986) (lf 51133398229021) (lf 51133398229021)) (lf 3162371)) (node (node (lf 14429905047) (lf 1135006070465789992) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 882810542271004722) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16040911047) (lf 3375425)) (node (node (lf 10805813393) (lf 16912449580) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 7453223270889304653832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16443662515) (lf 3178869))) (node (node (node (lf 1613957) (lf 13691543628) (lf 1613957) (lf 1613957)) (node (lf 16174669969) (lf 119860592590926) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 7231871364596804927524) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 14020102025499227422780)) (node (node (lf 13892722831) (lf 864776894657396764) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 882810541331480612) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763637916) (lf 990902974870536252) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326229)) (node (node (lf 14698127515) (lf 1638440) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 12818645052) (lf 68723839311917) (lf 68723839311917)) (lf 1925227) (lf 3260743)) (node (node (lf 55528357437477) (lf 6863008549512073887796) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 765686710423339016) (lf 119310502125705) (lf 119310502125705)) (lf 139104933028069) (lf 3416479))) (node (node (node (lf 11208417415) (lf 13422952464) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 105014501302310) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108004270019068054) (lf 882795691481989156) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1007711)) (node (node (lf 5570453523) (lf 900822190524940316) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 860280998456541222) (lf 35737953558553) (lf 35737953558553)) (lf 1892581) (lf 3162407)) (node (node (lf 121506840682645) (lf 109962840096812) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 990900776048754758) (lf 1564855) (lf 1564855)) (lf 1135039063198040268) (lf 3293523)) (node (node (lf 127005875364007) (lf 112162266251316) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 990866691792273416) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791) (lf 1080971122617221136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055535660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 13423345728) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679557) (lf 801722101559345172) (lf 1679557) (lf 1679557)) (lf 141303956283609)) (node (node (lf 1663115) (lf 837768490630152216) (lf 1663115) (lf 1663115)) (node (lf 64325255864357) (lf 105012488110088) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 9002839861568947552294) (lf 121510733439131) (lf 121510733439131)) (lf 8658034753)) (node (node (lf 98966516703378) (lf 360488) (lf 98966516703378) (lf 98966516703378)) (node (lf 1116998273120780468) (lf 891817740988891178) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 2007269) (lf 3408183)) (node (node (lf 1269903) (lf 1638444) (lf 1269903) (lf 1269903)) (node (lf 1459221259950268482) (lf 1098999268176199772) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 1974385) (lf 3178857))) (node (node (node (lf 1409359877) (lf 927847087293972544) (lf 1409359877) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 14362935382) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583932433) (lf 81370840268820) (lf 7583932433) (lf 7583932433)) (lf 16980599003)) (node (node (lf 112160656195722) (lf 131954818023448) (lf 112160656195722) (lf 112160656195722)) (node (lf 134702322458773) (lf 945837291984273428) (lf 134702322458773) (lf 134702322458773)) (node (lf 1567303803656044572) (lf 1098976173398392882) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3293443)) (node (node (lf 31337759285257) (lf 963870381587218472) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026805) (lf 105015708975160) (lf 35738222026805) (lf 35738222026805)) (lf 15503777959) (lf 3506497)) (node (node (lf 1319057) (lf 6862999539014284247086) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 6272640657369000624136) (lf 113812943986823) (lf 113812943986823)) (lf 16846315699) (lf 3342709))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (node (lf 16107552912) (lf 8043744299713359953998) (lf 16107552912) (lf 16107552912)) (node (lf 48934106587207) (lf 9002758795676143108132) (lf 48934106587207) (lf 48934106587207)) (lf 16980599005)) (node (node (lf 13892706439) (lf 810733698323677212) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 909832139095752740) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248788697) (lf 1098986069003403332) (lf 17248788697) (lf 17248788697)) (lf 3440925)) (node (node (lf 14698111115) (lf 138551887888424) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 909834889686761540) (lf 68723570810909) (lf 68723570810909)) (lf 1925323) (lf 3244363)) (node (node (lf 88255274414894044026257412) (lf 9150404814656219037748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514207752328) (lf 828737102253850632) (lf 110514207752328) (lf 110514207752328)) (lf 1135043461982863588) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 10469212184) (lf 22541666230281) (lf 22541666230281)) (node (lf 8929061901273685835922) (lf 134153237332063) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 7748515306650433257508) (lf 66526426882073) (lf 66526426882073)) (lf 115457138689183988937637950)) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 882810541465698342) (lf 66524279136281) (lf 66524279136281)) (lf 1876131) (lf 3244331)) (node (node (lf 270363) (lf 864790088797028396) (lf 270363) (lf 270363)) (node (lf 11806492703664705601592) (lf 945866978798223434) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 138554170441932) (lf 3490135)) (node (node (lf 1035923583015338118) (lf 136351522422836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 6789140490831622602772) (lf 120410416439435) (lf 120410416439435)) (lf 16577880247) (lf 89620666974236)))) (node (node (node (node (lf 1335429) (lf 1597484) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 113262583201856) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644899552838074382) (lf 7231952420594004721684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153058410315284696)) (node (node (lf 13624369291) (lf 12080021528) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299797) (lf 860277698713649172) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 882796793409601574) (lf 138003407855819) (lf 138003407855819)) (lf 2105597)) (node (node (lf 1237015) (lf 109962840096808) (lf 1237015) (lf 1237015)) (node (lf 136352328261812) (lf 972870984376451114) (lf 136352328261812) (lf 136352328261812)) (lf 16443547813) (lf 3359035)) (node (node (lf 1564815) (lf 927853678659469356) (lf 1564815) (lf 1564815)) (node (lf 11953940561512599404548) (lf 6789068426640514777096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2105585) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1080969474624847936) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 16913072252) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 9002902902068126203924) (lf 1728595) (lf 1728595)) (lf 16846250203)) (node (node (lf 3154255887) (lf 1117004865827602456) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296204436) (lf 1098983322371915796) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 101162049568824) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 84628054252200188107210760) (lf 12482723880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064504365) (lf 105015709335608) (lf 33539064504365) (lf 33539064504365)) (lf 66528037642341) (lf 3195205)) (node (node (lf 352291) (lf 102266258800686) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 7453232278088559411208) (lf 118211393151111) (lf 118211393151111)) (lf 68727597867061) (lf 3424633))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 6789203550022498926628) (lf 135804250415315) (lf 135804250415315)) (lf 16980549853)) (node (node (lf 1224996691971784712) (lf 963856087935975452) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 972882533879054372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17181671584) (lf 3359007)) (node (node (lf 51131384569877) (lf 1135019264605519912) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899919687708) (lf 972885278027612228) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 16846250155) (lf 3211601)) (node (node (lf 1026919682161262724) (lf 900825490670485556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 945830694041911304) (lf 1663051) (lf 1663051)) (lf 1135041812513980596) (lf 3539327))) (node (node (node (lf 9740061028098951421956) (lf 105557411561496) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339638579221) (lf 860280996443275272) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 9002920925262728740900) (lf 16711885015) (lf 16711885015)) (lf 2105535)) (node (node (lf 14161240211) (lf 1135017067730141212) (lf 14161240211) (lf 14161240211)) (node (lf 31339638497305) (lf 945860936248999974) (lf 31339638497305) (lf 31339638497305)) (lf 1990891) (lf 3457325)) (node (node (lf 221199) (lf 837769590141796396) (lf 221199) (lf 221199)) (node (lf 12953526433) (lf 111057654505546) (lf 12953526433) (lf 12953526433)) (lf 7584210991) (lf 3277145)) (node (node (lf 22542605918217) (lf 9150449851752004452406) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 738671709728833556) (lf 1679437) (lf 1679437)) (lf 9150697582724241866934) (lf 927831143905607708)))) (node (node (node (node (lf 1335431) (lf 109963242922036) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 138551351017536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855776895174) (lf 8117396136133673811988) (lf 130855776895174) (lf 130855776895174)) (lf 1153058410180837560)) (node (node (lf 13758603403) (lf 12214255640) (lf 13758603403) (lf 13758603403)) (node (lf 101716973740181) (lf 765693306889125908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020867820175514) (lf 882798990016872490) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 17249018049)) (node (node (lf 12282159251) (lf 109963242799144) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1098983323848310826) (lf 102816351084699) (lf 102816351084699)) (lf 7986815079) (lf 3506491)) (node (node (lf 4362346525) (lf 14362001452) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878448541828) (lf 6272631650169745866760) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7718199347) (lf 3457393))) (node (node (node (lf 11074084997) (lf 1638595) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 131955086458956) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 1098959680724336660) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2072701)) (node (node (lf 5301985295) (lf 16107044888) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 765702102982148132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353229) (lf 909834881834975292) (lf 16980353229) (lf 16980353229)) (lf 3490065)) (node (node (lf 6107389979) (lf 1116998268757737512) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977645) (lf 108864469516348) (lf 35738221977645) (lf 35738221977645)) (lf 13282160193960349040680) (lf 3342661)) (node (node (lf 1400995) (lf 117659421818926) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 6789167505832317108232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13724936103172250566708) (lf 3187075))) (node (node (node (lf 11208302727) (lf 9663873040) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 138554572243056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 828752495416639524) (lf 135804116164807) (lf 135804116164807)) (lf 1056879)) (node (node (lf 1319057) (lf 98966515908636) (lf 1319057) (lf 1319057)) (node (lf 31339772813353) (lf 105014367158308) (lf 31339772813353) (lf 31339772813353)) (lf 876647) (lf 3195173)) (node (node (lf 10478164998020239958036) (lf 16107044904) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516151) (lf 107759119622212) (lf 516151) (lf 516151)) (lf 16980517093) (lf 3162451)) (node (node (lf 56628540203047) (lf 13423247412) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 882780300735184904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147479) (lf 918841536031588368))) (node (node (node (lf 109960827576454) (lf 136347495235608) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325524299827) (lf 882810539452432392) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 765703200144965670) (lf 1794139) (lf 1794139)) (lf 2023663)) (node (node (lf 10182836931263069331474) (lf 131951865233436) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524816023593) (lf 990883183862710310) (lf 66524816023593) (lf 66524816023593)) (lf 8929278100447367282850) (lf 3440943)) (node (node (lf 516111) (lf 864793387331960876) (lf 516111) (lf 516111)) (node (lf 581699) (lf 115461539561554) (lf 581699) (lf 581699)) (lf 16175194319) (lf 3490139)) (node (node (lf 57727112241161) (lf 900825491073138746) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755205) (lf 7231871355800711905300) (lf 6241755205) (lf 6241755205)) (lf 66527500640313) (lf 1080953531236483100))))) (node (node (node (node (node (lf 286725) (lf 548904) (lf 286725) (lf 286725)) (node (lf 10920940896786378440740) (lf 117660227125306) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679563) (lf 765693307493105684) (lf 1679563) (lf 1679563)) (lf 136905775554777)) (node (node (lf 1171595) (lf 138546786959384) (lf 1171595) (lf 1171595)) (node (lf 33538930286613) (lf 945830694914506760) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 828753594928267302) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067569)) (node (node (lf 99516339626117) (lf 105557411594280) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184567) (lf 105014769451050) (lf 136902151184567) (lf 136902151184567)) (lf 7852564549) (lf 3326259)) (node (node (lf 1319055) (lf 1116998268757737516) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 118760074444888) (lf 1663171) (lf 1663171)) (lf 16040911023) (lf 3514795))) (node (node (node (lf 1335443) (lf 1135009371618508858) (lf 1335443) (lf 1335443)) (node (lf 164930771066916) (lf 13826064462) (lf 164930771066916) (lf 164930771066916)) (node (lf 7583948877) (lf 909808493555843092) (lf 7583948877) (lf 7583948877)) (lf 8255135803)) (node (node (lf 85771571773572) (lf 12885426200) (lf 85771571773572) (lf 85771571773572)) (node (lf 101716973625493) (lf 882810540257738772) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 9002839868166017318962) (lf 68725718605853) (lf 68725718605853)) (lf 3187075)) (node (node (lf 963870385950048390) (lf 864791188308672552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 882803389875388466) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040911015) (lf 3408193)) (node (node (lf 12953329821) (lf 1135024762163740716) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 8117306057544056471560) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880275) (lf 3195253))) (node (node (node (lf 11074183301) (lf 13691805772) (lf 11074183301) (lf 11074183301)) (node (lf 16174817425) (lf 131955220676686) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 7453232293481722200100) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 14020088513050675216444)) (node (node (lf 11745222795) (lf 109961632088092) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 882795693293994020) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 1098989367538040892) (lf 778331) (lf 778331)) (lf 3424537)) (node (node (lf 12550627475) (lf 119860189937704) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 134148203995196) (lf 68723839311901) (lf 68723839311901)) (lf 7181262891) (lf 3342663)) (node (node (lf 88255274414894044227608610) (lf 7084369478396991160372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 119310502109321) (lf 801715504489578504) (lf 119310502109321) (lf 119310502109321)) (lf 139104933028021) (lf 3441021))) (node (node (node (lf 13355901063) (lf 113259361976336) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 107764958093380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108004270018969750) (lf 990882084149493796) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 974959)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 860285396503117862) (lf 66524816023607) (lf 66524816023607)) (lf 1925349) (lf 3309863)) (node (node (lf 14832378013) (lf 11677319212) (lf 14832378013) (lf 14832378013)) (node (lf 1564847) (lf 108864469794886) (lf 1564847) (lf 1564847)) (lf 138554573144292) (lf 3342675)) (node (node (lf 127005338427527) (lf 117659824472116) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314784459) (lf 1098953083654569992) (lf 129207314784459) (lf 129207314784459)) (lf 16712130775) (lf 1134996725959720976)))) (node (node (node (node (lf 1106053) (lf 13423108140) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 1117002671636545600) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810637) (lf 801722104512135188) (lf 1810637) (lf 1810637)) (lf 141303956283577)) (node (node (lf 11476787339) (lf 864790088797028376) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 74773770788872) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 882796790993616934) (lf 138003542139083) (lf 138003542139083)) (lf 8657969217)) (node (node (lf 98966046916740) (lf 117653515894824) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 891806191083634730) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1876165) (lf 3424567)) (node (node (lf 1564827) (lf 117661166649388) (lf 1564827) (lf 1564827)) (node (lf 1459208065340948484) (lf 1098999263142862940) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 8657969257) (lf 3211625))) (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 14631370842) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 184725470298188) (lf 1098959680723976212) (lf 184725470298188) (lf 184725470298188)) (lf 16980598971)) (node (node (lf 112160656146564) (lf 136352864600088) (lf 112160656146564) (lf 112160656146564)) (node (lf 828761849185206420) (lf 990873288258060308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567320846287716380) (lf 882806686598266936) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3178761)) (node (node (lf 48929945329673) (lf 1116992771199516712) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026797) (lf 882810542673657912) (lf 35738222026797) (lf 35738222026797)) (lf 1108016365720617126) (lf 3522881)) (node (node (lf 1581217) (lf 900818893197967406) (lf 1581217) (lf 1581217)) (node (lf 127008023060679) (lf 6789149491433807593480) (lf 127008023060679) (lf 127008023060679)) (lf 16309182643) (lf 3252619))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 131954281660560) (lf 119861129461846) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 765702100633337892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050869)) (node (node (lf 13892968591) (lf 837755296490553372) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 909817291058266148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832836769) (lf 3473693)) (node (node (lf 14698373275) (lf 13690830888) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 909834883244310596) (lf 68723570745373) (lf 68723570745373)) (lf 1925291) (lf 3260747)) (node (node (lf 98967120789636) (lf 7084387492795500675124) (lf 98967120789636) (lf 98967120789636)) (node (lf 972888033719779464) (lf 828737105206640648) (lf 972888033719779464) (lf 972888033719779464)) (lf 9298276040563618513076) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 2953117720) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1482805) (lf 860268901815189512) (lf 1482805) (lf 1482805)) (node (lf 189124053770326) (lf 882795693897973796) (lf 189124053770326) (lf 189124053770326)) (lf 2105595)) (node (node (lf 12013723795) (lf 13423050780) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 882796792805621798) (lf 35737953542185) (lf 35737953542185)) (lf 1925351) (lf 3309867)) (node (node (lf 270351) (lf 109963242799148) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 972888576562495562) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 138554573095116) (lf 3178841)) (node (node (lf 1035927981061849222) (lf 102266795671606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456770) (lf 738671706776043540) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577781975) (lf 837759151358033948)))) (node (node (node (node (lf 1597573) (lf 11678277678) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 117660629778496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 7305739396888977145876) (lf 131405532717255) (lf 131405532717255)) (lf 1153058410315284664)) (node (node (lf 13624500363) (lf 1116991671687872536) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 738671709124853780) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126020867820241098) (lf 990883184466690086) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 17249050817)) (node (node (lf 3691192343) (lf 11677319208) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 990896932791222314) (lf 1531963) (lf 1531963)) (lf 15369543845) (lf 3391803)) (node (node (lf 855771900466610318) (lf 13690830892) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026932878649893058) (lf 666607515668217864) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1990771) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1135012670153392192) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 1117012567778066522) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 9002920916466635718676) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846250171)) (node (node (lf 5301739535) (lf 13825064984) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 1098959680724262932) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1098979471933276216) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 1269787) (lf 109964048203816) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1098983324787834936) (lf 33539064438813) (lf 33539064438813)) (lf 66527500738601) (lf 3227973)) (node (node (lf 417827) (lf 105564793733166) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 8117315064743311228936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13724936103172250681444) (lf 3449251))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 131956025983066) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 801730897652367396) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975708)) (node (node (lf 1187983) (lf 95667980976156) (lf 1187983) (lf 1187983)) (node (lf 9076653868811560468630) (lf 972867685841567780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17181638816) (lf 3440927)) (node (node (lf 10478020867438799962132) (lf 13825065000) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 990899682979577924) (lf 1564735) (lf 1564735)) (lf 15772246187) (lf 3244369)) (node (node (lf 1368103) (lf 7527136372163099492404) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 990866690986704904) (lf 50033081294923) (lf 50033081294923)) (lf 1135043461982748852) (lf 734172510832263184))) (node (node (node (lf 79174032212100) (lf 13422100504) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325255864371) (lf 860285394489851912) (lf 64325255864371) (lf 64325255864371)) (node (lf 136903762043081) (lf 945846088681275428) (lf 136903762043081) (lf 136903762043081)) (lf 2056439)) (node (node (lf 14161436819) (lf 112160655638556) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 945847187588923430) (lf 66524279119913) (lf 66524279119913)) (lf 1925315) (lf 3522861)) (node (node (lf 778267) (lf 109963377033260) (lf 778267) (lf 778267)) (node (lf 17248559289) (lf 1098989372571549770) (lf 17248559289) (lf 17248559289)) (lf 7449731119) (lf 3293529)) (node (node (lf 57727112241189) (lf 131953610063926) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996997) (lf 9002749779680795328532) (lf 5167996997) (lf 5167996997)) (lf 2039929) (lf 927848736091652124)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 927853686846767180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813011087502) (lf 828743702276407316) (lf 113813011087502) (lf 113813011087502)) (lf 2056315)) (node (node (lf 10537279621) (lf 1116992771199516696) (lf 10537279621) (lf 10537279621)) (node (lf 134702591025331) (lf 860285395295158292) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126020317460381850) (lf 990885382684377130) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105585)) (node (node (lf 14429642899) (lf 918833285130780712) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 1098971775352168490) (lf 138001260109995) (lf 138001260109995)) (lf 7047274567) (lf 3277117)) (node (node (lf 2214797329) (lf 14630469676) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 6789140484234552836104) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 3482023))) (node (node (node (lf 13221568645) (lf 119860190535770) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 136353133035596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 6272640672762163413028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727329235005)) (node (node (lf 9731956875) (lf 16643981336) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 860285396368900132) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 990899676335603772) (lf 14832738461) (lf 14832738461)) (lf 3178773)) (node (node (lf 10537361555) (lf 1135012667535654952) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 108858027065404) (lf 35738221977629) (lf 35738221977629)) (lf 13282196222757368004648) (lf 3162439)) (node (node (lf 1466531) (lf 131953073193006) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 765686707470549000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104933028083) (lf 3219847))) (node (node (node (lf 13355786375) (lf 810727101253877776) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 138555109113976) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 7231952429390097743908) (lf 135804116066455) (lf 135804116066455)) (lf 1056863)) (node (node (lf 1204243) (lf 9297969746852769595420) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 90166933577764) (lf 31339772813337) (lf 31339772813337)) (lf 942183) (lf 3260709)) (node (node (lf 10537361557) (lf 16643981352) (lf 10537361557) (lf 10537361557)) (node (lf 516143) (lf 1098986074036666436) (lf 516143) (lf 516143)) (lf 16175112397) (lf 3195219)) (node (node (lf 88859811120685952419553314) (lf 963880283500363828) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291179273090748661770) (lf 9002893888271801679880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147447) (lf 927848735286345744))) (node (node (node (lf 109960827576452) (lf 105557411594264) (lf 109960827576452) (lf 109960827576452)) (node (lf 29140480991253) (lf 882780300131205128) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 7231889380094826070054) (lf 51133398278219) (lf 51133398278219)) (lf 2023615)) (node (node (lf 10182836929063844724740) (lf 136349911810076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 105014501376038) (lf 66524816023577) (lf 66524816023577)) (lf 1876069) (lf 3457327)) (node (node (lf 778255) (lf 109963645501484) (lf 778255) (lf 778255)) (node (lf 614467) (lf 115455701016658) (lf 614467) (lf 614467)) (lf 16175194287) (lf 3244381)) (node (node (lf 31338833158153) (lf 105565599039546) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793849541) (lf 747678908983590932) (lf 121509793849541) (lf 121509793849541)) (lf 113643749955258445950812216) (lf 1080971123422527516))))))
set_option maxRecDepth 524288 in
private def p20630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e543c047758f2a1dd238fc7950e3d1dfe3d7877e8eaf1ebc3ab474d8f5e1d323b8c7bf0ee11d563df875489c71ef427146a58f7a1a923aec7bd0eb919b63ea866c8f131f4c33646d98f9e19b2271c78909c51b5e3c584e283031b640c046d58dae0602356c6d503010036356800c8d4b1a94006435b80920e7218dc35b0635113e264844e88a313242284415899610521eec37f07b90f861bf83e087b70dfc1ed443d870210f211bc1bd046d1e3e1c1878e91330d8c44c439b87060e6a6a7c3611a9d34be1b18d50842714b469741cf8372073a0f3c5470425032e06581e69a6716bc6994d21870e348267ec37b19f933ee0df8cfa9a4b0e1c6924ced86c633b266bc4bb19ad0a9e02382a6847f0d9c11f4217837a085a10dc1bd043508660de8218999f0e1c667439787060e5a1f7c38707dd0b461b282d085ab0d9416a42d786ca0b5a221c38908850cae1b1832a864b0d8c192432386c60c8a0f7c1bb03dd07ae0dd81ea83e306ec0f8421d837a0872132c1bf04c909a60df826888930e2422441e9837607a21dec38507790b3e1b282ce84db06fc1364267837e099a135c1bf04d5087e0de821e877f0e141df43bb870a0eea1dbc385076d0ee61c283b887e30e1c1f843f3870e0fca223c389088d0de61b0837893e30e144f84d678a22347a4e6c1bd13990ab628a82ac809706e402542d386ca0b4a363c7b70d8d07b629681ec8dd31edc3744d658e261db63c3876c8e1f1edc3874d638b720e4c0e987aa846f08dc047821a9a9301840638d268f1f143c3c74d478ab2157427e49f180d214b41df4927837e18bc314826c818f032c063802887270dec1c9489b924e226c43b82e51251226e17d889a924f228c4f882e9126d11161c484448da71cc436948998c5e0c921cdc03f073521ce2bd857909f91ed63db87b485cf2264493887505ce21ca493c2ff05da249a44cc30105d60bf444c45178a2e351a497c37b006a03fc6a48392888b16bc222489f925e227a6b0c5ef075e119a222c0f70889357e020807e864f0d8c19349f580ba01da497c9f505f60b9449749f5927a0ba44fa489f913e21f417188a89abb005c00f80769aaf35546ab4d5b8076042c6acc01b00ed355e02e81ee9aab14ac293868284b706dc12d4d53871203b42224d518c5e0c9a68cc6931a31353e34b83789a9b0e24222489b91360b8c4514d4b8a220742671c7910d6b1e1435a46f999c61be2194c3630651276e1b1862f065127362ab80970439161e281853e8b07161c2c184fc912f1a7c26b488b8a060e4a16dc2db1116225c4e382ff1399225e17282ed13b5222e16d889711160b9c447473b8cee19bc30d4213836a021410941d5837207520e9c7850e75012e28b804b03a51b0e3c286c283ab010c0ea4d498e7a1b1639186c49a8f012c0e84d45897e13526a1c4ef09e218ea6a0c4e709d218ea2ebc52d0bad079e33d867903ce08fa69fc0c5084134f61b086a3035e0de269dc6a309a934de344836e855b06e41568d369a7302c434886829a6b1a8c69a47018f7a1c0269bc04703a534d60d784d69a6703dc22442bb86ba0aea358c6b10e690e4601883909a630e1403180cf077d07b60dd8069047a07b2697c2bf0bad34b60918029027e065a695c7251a531f4437c4d1d8bbe3472058c62b0c5213f2056c0ad002202c2693c1bb03d9349604683f08baf06ec2eb4d238aea07641194ce7819e339a690c08d07e5347e02181d09a3b0d740ec8575046605e415e4d1b86c618dc68cc5790d05345e1b186390d05345628281ca9a2701c4688c6dd0d631efc3584d0f81b601da686c7330725073e02181ce8c3b18bc34146198c3a19c430c4d0b82d202ba684c2030391341e01c80db015534160d88293044207321cac37b07290b4e2f9812505a51d263a487bd0e65340e00c801100f534063a487bd0db50e361bd838c99ff05a40854cfd8a0e00d41ca4cfb8b5a18e41354cf981c6040267bc509052e073267ac5f3024a1192360c7950d8133ce08c85dd026a180c36487870f7133c61ae81170bbe0af43018cef8e161f443d841138c5a126a086c1130026043203fc08b014d01f603f800f00f9042666e810899db18dc1924ceb811608d410d4ce98212008466e80dd014d337607480e7032d1b9666e86e499cf1624210439987060e62669c1bf054a334a671c7d10f2d1cfe3de8748873b0e0c1ce46a78d4e1cfa003c007000a09f46714cdd8f7a1e323b1c38319b91aae3558762801300240008ce58a3e0e923c7c40907391aa6354878e8b6f14fc26f85b699c70c642cd825c8e831aa43a042a783720a9c0e74ce18e9a1ebc3b04cdf87060e6a66ec513073907460dc81d099b71ef437246ed8f5e1bb235dc1b903a915be3cf86ba8247047c09180288ad715bc273856a99b3048408e802899af18b466ac1450935175e03481ee82fb05f40ba8623063619142e8c7150fa21f021b8c35906e10b7e2eb84e90ba10b6e16d82df05f20b8444c42df85b627d416f88a885b70bcc16d82f1113d334e07585a504d1329e0b08165032d07260d881c89947329c6518cd318d609cc6564ca7994e0a24138828518b5334e13b828d18ad328e6518ca7994e09f41498c54994f318c13c8ca6994731746518281196d33460308065032d333e0228cce82230104088438f86f60e3a667c4030739) (ReplayFast.packedGroup 6 0x359c55c80330362012c1378a6506c60d5c1b2836706c203fc0808199143a27fc4db89f3105e171c09c8117143637e43898181017602e40064ae58b362b945734e1781c6038457a8ae71c270d8c1b280f70b5e09b2708c54d0ac93596022839c95cb0d8c1b285970b3209b407b8af484ef09dc4e3cd67157208844e3427786c60d844be89ab04ed272606d8248938f2b944d5c36306ce365a4b4c5a504cd1aee1b283610c220c3a28ac50f08120e5a1cdc51f0b0d0ba62298d52855b144c1e3839a84eb0d941b089c911220b944ea404b80962b9c70882748097012c55c836506c20ab413ac36506ce09d44d58363138a25a41058d9715c9012e28a804a84ef0c64572404b8d762b9c0258aed1aca09d41b28361160209dc54c82e9006a385c4e3859b04b61c1438086c30f4a03fc2dc82ff1c251aee1b1836504ce099427480130d75385e708828315cd09de580836306ca0d846ed8e1715ce09dc574830d9c2a0c326b2caff0a0a140c55c804b15d909d61b28361061609d2174c36306ca037c070826515cd0946069825085c73594228427584ea0d845748e1b05c60ba44474e1b90e20b9448d4e1986ca0d841854e1796020d941b08aff1c2a27b418685fb15d1385633a83650cfe0d84185861684eb3844573836506c209d455c82ad84e6384a13ace1115ce0d941b08275160209dc70942759c222b9c1b28361055a2a6413a8e1386162ba2708c36306ca099c1328ddb09d216940098a990d762c0414b8ab89c1f0d941b3805d03d137fe2368dfe9b1336240e44da58b5a3692706c6230c89382e34f8d189c1306b444b4d7f87d635fa688c0731a22072a703c39f079902fe05f80c1005136f634a8dbc9aa31edc6a883729a7706bc69d4e058be20b5a701c1ad09ad38062f0811b057936761a7820b1b3937fe08c85dd089d1c6638787189bfb1b8c36b4dfb8b620aca6c0c33b1b0137e617681170bbe0af23dec5390f7937de09284689beb17742ff40f581ea03c40cb4df38d1218842518d929be30d8c0a181969b7f03342be8dbe9bdf050c1944dc1843616046e046278b12033c21142a1865e082c31340478542011a6f6c31b06e21c5c3934deb811637a26e8cdd1072937a62a7821a9bcf050c6974de5823617840c087130575378e01c80a69bc314342e74ddf80a6078a0b9c1730635377631086449bb703ac1324dd9824a119a0bec20b02f9375e1c4838709310fa61f4814d093937561f2866f0ce612740c684208f9b1f340ac4d818272188c6c081589ba7010405346ef801a1bba6e8c53f1b9f1aa439a4dcd835236626e5c57d0752108a6e4c6b901a9371e022878e9b8b33740874da786c6369a675cceb00ed0e6601f83989b871b1c39483729b83155c21043ad875a107a28ac51503a936fe1d684229b7b12f426a4dbb8d4606bc6dcc40f09a936de39184869b6b06a425f8d989b670dc46d8c1590da21cb2128c58d04a136be6c483929a1b1a546864d9b80d60f32696c09f1a59050609c8d9a827f04fc0a080289b370cec6cd4dad8b46354a6d5c14313b536a62f586829b4f18cc1938da58b521a0a6d1c5770461011e02386ba9b4314fc35486dc9aef0d1c6bb4d9f8cfa08fa6cec1391b37188c18d4d998d3e13526cbc54f043136563448d9386e236463228d8f8f2a1c9a6c6c695097a346235cc1350d8e1ae26c5c1cb1b131b8c39e4d8786de1b2409a4d8599b20b526c1c639093d360632287cd8da61f32313c13d0c4e0c6a6bfc3ab09f935f628783969af735441b84d79823204d26bbc68906e135d60a2849c9ae714b41de4d718c42121a0bec6230c8a05f43e08d29046135160d48d449adf053c31c849c9adb0ea4211867d08cd35ae0ce8d698d1e0dc26abc4b909a9354635e872c9a1b13046864d49811a02ba69bc72f0f45347635287329a3306b426a4d1585f60daa686c1a909a91b26364872c9a0b15dc1194cf78d561ce2679c1a909ad33c60478097084133ae02c805b032d1bd637a822699d306043c44ce58afa108a44fc01900ed222e2838d628fab0ea423347d381ee16bc13547d18a0e34323e7c04119d116de28085b68f8b06ec6ab42eb85d634723e1c46d19e51efe0dd8d488f7b0bb467847b7833603523d7c031111518ae3158d1885cf0b9c44f47a986b234da1c8c37b07211e7e1be8ce48f0f00cc67b47858a1234123bec1b11a290f8e0de8cea86e70d641b9423186be08c21d3c37f07c50e861be83a086bb0df41d342bd86ba0af20f1c1b303c5077e0d981de83c306cc0f0423386be08ca116c35f04590f7e1bf83de85730d7415c422f86be08ba0e5c1b10395071e0d881c6839b06c40e6425d836e09721b7c35906dd0db61ac836c86d70d641b54731806a0e3a21dc38108750e8e1be83a2874b0df41d24437870210da21fc381087d10e61c08438890f131c243472f8e621cba37bc7310ded06063c381808da31e1c36847538f0e1d4a391c7870ef91af63c386bc8d931e1c36446e38e461b8a35bc7230d6d1c1e3918706801b1e1400647838f0a1e0a3bbc7850eed1d663c287588ecb1e143b2479d8f3e1e7237fc79f0dfd1bd63cf86f48dd71e7c375476b8f6e1daa3cac7c50f851c5e3e287168de71f1437946d98fa21b62356c7d10d591dee3e8877a8ed31f443b447158fa21c52385c7d10e151e2e3ca87a88f03)) (q (ReplayFast.packedGroup 6 0x1e1453d488d95720034446800d15722a244e881ca95131b74354800d15322ae45a4851f0a7e0d941b085fb06262cba446c2031c3507c60068a9915722d2428f81f10dba1aa429e85c38b1a15aa0f8c36506ce072c0178a7d0ada017457f40e5801a2ae416d830d03e203943c986e30396071c01b837d93562c241108b3883e30d941b082010406383c1898a7881cb003455c8a99111a2d2428f853d001a2ae416d830d16be14342c682751506170c32a8b390ad22a645a4837d036219ec1b1818f06ca0d9c277854d0a9e07c45a6849d1612013400d805d010a0884223826d14fa071c5a88b25005e1b6c07286a4950714342e684f50ac927460178e1a911b003455c82db061a388a35dc4e509de15a2226c36306ca03ac136444b87fa2a2216dc2db15890f662a68d2486bb143432a85cc85cb0d941b082e706262b0216dca9915922b741b283671c1e29c40f481eb1c3e006400d84ef09e22afc1b18367043e2aec0db80550a3e0dec16d87330d4e0e941ae841108960fc46a68acd15a2151c57242db86f61eba13ac2e5061a2b1422682db153209d47078e2b0c2229c454a8ad5079e04bc448427585ca0c3454c8e0f15820f3413a42db86ca0d8416d83d8889b2b741b2836115c238544f685fb07b30c3c56042e5861a2a6417283d916ce2d241bd80371c1e113454043d99c3a0f6470a836506c20b6c1878b3487b30d941b0830b07b1174e01b8e2703950f6628f80370cea19fc30b89ed1c1e0e6c02a820303961b6c37086dd0d4e074c35483a5072a109c29e439b952217ec53c42e5861a2a6471482e500660c3454c837b07362d9c1ec844d8406072c37081d30f5d0f6654c8b0087372c0c1ec89d1073608047078e1914f10f6607080551c4a0f6459a892f06ca0d84097830f0c222e1a1ecc033025a07fc68842e5861a2a647168b030ba601ac1ec8e251562113435d8b3505ca26ac58d444d832619fc23383cf170e277c2268dad16f90b961728b4487b301ac581830d15320d8c5b3820313562c3444686bb15e60f3c1ec488d95322ccc59e82e586c60d941b08319139e2714172888c8ba72a644e885d3160127467078a8c8ba738b45818a9906c60d941b3839b04022cac0f481eb1c1e29e400c84ef0d76087c1e78a7507b30c644e8439b9c2e00dc1bd850d036219ec0c7836506ce072c36d86e10dba1a9c0e986a9072a0e6c2fb82df0ba61954278859709ea168c0f884e30936013400c805d074a0fcc1ec8a829c5b2a64714cb491c3b2d6c70d851f06ca0d84101802f03961b74354853f0bee0b6c1878b2e95eb13d42e7430d84de38741868ac515ea2c92186c26f1c3a38a455f827115820c34714826f1c3a2afc1388ac11c562a5413d8ac29c572a645648e0f14e201540188add0a3e064c33f86bb08ce2b541c987330d4e0d742268dad15a109c61388ac29c5309bc581827916562bce01b8a99168a2cf41c98af31c1e29ea595ce0f168a080c53d4b039c3a2cac58182031c1e29da581cb03006e36bc0e44b0393562c0c1108b22861b0d941b0830c9c4f1b74354839a9c4b00dc1018af30725387e1b1836506ce387c0f44e23806e36bc0e54e2183a60e4a70fc01b04da13c40f54e1d86c60d941b3826704ca13c400d81f092d30d8c1b28b5f12d22c9270dce0f14f91e7e54c836506ce07a40f58e0f009a00642778a8115060fc4208879e9c2f2a641b283670a32147c0f8805d15012c067078a8095ff13bc0f84afb8f3e01c4215853c95eb09e459c4af3805e147c02a836706c21cf439a86b70d52094603882510a792ae6006836506ce2ae4576c4e503d52bae01782810ef92ba62a383de95732ae400642778a020a0c13b47458d561d12573c4cb017a060213bc59b04ed2b962ce84e295730d941b3839d001e07a254cc36506ce14b403481f08097153469040498a1e0e72006c00d1532012c5768ab900920e74025850f15d92ae6025840d15d920be03c801901511e3e1b383610491012e0258afb07fa2b92025cd671572012c137882f0f1e2bb42858037039a1b840e983950f1e2bb4573800d15320fdc579804102d235223c7c00d153201243c74ae795ce102c5764ae787ea2b964178d671572012c137850b006e0734532c6e103a60e521d0c51f0741271e2448d2092fb114c498c05f077902e6042854707c1003670b89310dbe1e2c025826f1ace2ae401986e10d8604044be800d01722c02006c00d009609bc57285bb068e2baa05ccd67157200cc70b804b04de02e457d89310dc21b0c080800d06c619545758331068e282a4becd6712fa2ae205cce171ace2ae4019804b04de24c405c86e09263359c55c8033126225f62828afe9263359c55c804b04de20bc0e640b98d8602e2006c00d15d502e605c810084ef17e42dc400d801a09dc573400d9262359c55c8aff0a0a012c137882f138e00cc0e686e10d86385c080897d1602359c55c8aff0a0a012c137882f138e00cc0e686e106760032498c36312fa2c046b38ab915fe012c14f8ae9040224c24becd6715722bfc282804b04de20bc4e38033039a1b7c3c586e10d8603e41b183610b622b941598e1315ea33e42dd833b12f9271e54c804b138e0a74573827715d524c61b08930938f2ba46b38ab915fe08044178361120d20be4e38aea817710341ce40b982aa2baa006c6c31c2e) (ReplayFast.packedGroup 6 0x271a16dc25d0e0e1b5a15bc68d0bfe1eec3978372854b258c0ec890484e32b0c1b1836113562aec18c827111ce0d0c4ff42a386c60d8415188e9068a238a151c36306c20d0c1a78a0084e30d8c4c0421189ea17320f1c24f0b99074655f800d056e0d8c1b2836104e207444e589f313de0bfc4fc81e30b8e2b0c19989fa83c72afc1388365001a0adc4e582d90561074600682b706ca2272037c36306ca01bc0f18d67158a0a8c13781d115c20a942d28211152a09b456082db0026008417280a7001a034c06d8a7100a607e407242e58a1a2a5401a8189031e054c0b581010caa103c3608739072a15b42a683f7159908664d58aba83a301bc7098d6703c60a8c1378ac503a2113454a836306ca09b400980df00422b442cc821905ca16e210cc0350f561b0c0e9810119fa054c1fa80ae83a3384c568859904de0dec27a8219157607441be83e10b761e943ae843d08fa3484566854706ad0f867098ad10b3213d410c8abb07e20df61fa840f080e2b6456680850a8e11fc21e8ce107c107467098ad10b3209bc00281d1152a2b0c1be87390f1616ec31e863f15b2103c127437d89ea2b442cc826f06f60e541fa837d0b760fc631e824e86fb1e940208219157619ec0c783570a8e2b34046804b1a16126a1abc00d0366138c2908adc8547384c1b1836504ca376c1338013004216945708ad1158a2a5401a85970312063c56182950546093c2078ad902d618fc0aa88de854719ec33a863d0cae16ec20787ab015e1b0c0a98cf883c7078c280850716b5078e03781e30a062e44281836306ca169413382a315b9078e12a8ac512d20a8c5af406f83820654037878e838f004c01080aa825b00e403c80ff803202aa041c039105d01be0f181c71562020c07f81c7001a00dc06981f30516072c37086b500de04b216dc0df05b5020e07f81e3038e083c1ab8b35006e384c1088a6b16fa2e4414b808303950d5e069800d01b629bc187c05301c908461b183650b4a0a7c133420f801a07d4096c0db151903fe0f181c71c2609540068a6716a22a9c019820f0f1e0c3c1088083039607d409640838b32038c1c0800d03660d5c36d86e10dbe1d74361878b087610f467c80ff0b7216ec23685dd02321884253813b03321a1430187c30f72014c39181810d4a020c243421181a600cc108800c861f034c12a820f006600344b48b5f053e2cbc108c1f303961b8435a806f025b036c53e406f80a604b4037420f84de0a5c4b441e3838e078c5ad41dd83ba084427141e386ca0d8c6ed829d04de0d9c1b08037041e1eb437181cb1392078a107c36506c6376c14e826f089a13d42cb80eb19a601041078219172216ec1878b070c7e33fc58b430f8bee0d941b0830f05ce2cb2187c59704de16ec31e80370f0a1b840e9839507ea093e27484f50ad908661b183670431083e709836519a603ac01b83631bb609bc22684f50b2e003433d818f041e07cc0e586e103a60e542dc83f5043e126c5c68d2107f62dda10fc04119fd083e1b283631bb60a74137844d0b2e09542dc83f083c700340f981f514f1071e006836306ca07dc0e3803703c6376c137824e83c7071c107803706f6003429081f706ca0d8410f8a6f00a61ebc399873d0e6a336c37186a903c61df42c382e104de17dc1878aa0843f00dc006852103ee0e4c39a86a9043d083e0e3820f006e00340fb824f9b5e1df210fc24f0a79083e0e3803706f6003429081f71c2606cc1b1836506ce09bc14b826504ce037c010859709ea169410f8b1d17020df40e483930e66138c106820f13690df61bd800d03661b6c370875d09c6074c21e8547072a11f45bb83f50095071e12a836306ca071c1378ddb12d20a5c5534251880e012a0e3c00d03ee09441be81c684a3094453e836706c22722127c58d06ce0d8406d824e84a31b7435486e10d6a003429081f706ce0d84029802f04a11e7e28f805515f5174e02a85d28dab01c4671853c8ba7104c1d2400d801a19d40c48db88b87147c29e42e58bee0b921f8c365166e334c59043cf94ca072a186c037006229c216dc0e306c60d94709826d0b4a2e020e8c0e101c62afc7098ad081cb00c41c986b100e1003600681d101c901ce10280310e7a1cd435b86a900e60bb42c341d186ca0d9c57681d084eb13bc2b641d186ca0d9c0f4800f03a1039655c80e5032b06542828503158906565ad850b15b9039655c800d01ca383c0ca41f18e1e1b520caca9916ce2d6c0ca836506ce0d840f481eb003213bc1258ce507e20f345b9841307ee287a072c00d15720b6c13a830d0cea19fc07285f7079e185c28685c70ba607c42e9803703961b7435485c30a85174e10082031c1e29e21e7c00d15721e7c2fb8a9906c60d941b38e0f03d207ac70f801909de146410f888d0ba6080c5488a7714ea18441e78a7b0632280a2e9c0370ba522361b3800d06ca07ac2728e0f15722d7c53e85c7040607c23cfc5f706ca0d9c70781eb1c3e14643cf8a7d164a080c6d08aea8f3f00dc3cf85d383960e6e36e86a90b0d03960068ab905b60c34072888d06f600dc3cf81cb0dc2074c3d7830d05b61e7c70785b115320d941b08a810ba60c4c1cd479f806e0dec0d8836306ca0d9c10181e903d6383c70f8e17003213bc53b821f0b3629d44e886db0d4e138c2a3879e93a30d8c1b3821f14ea))) (q (q (ReplayFast.packedGroup 6 0x173a2e8c52515d905062e881409ac712e46ba4d578dfe1c426a8c5490ac934ce07b844695c32b8426b4d23807201e268ac47b1c1134463408aeb81de2baa687c50f0799342e29283be9a1316941344cff818a107a55fc68d157d2b263468ac899fb11b45164cef804209aa671c525076d162e27284e70b1533860448087032d337e2a8821a99bb024c0cb4cd382be02ba5c8c00f003202ba5c6c041015e00840854b878982382a5c0c4a31bb917462e88e0c902319e4339840f0cad203e408880f09f92a9e6778aa696fb266c4cb83d7133d27460c284d492d7274410748cf85e227b2466c18508c90cb619688cd066225aa196c33f065a233a5bbc14b04352dce23c8e0296cf15242b34b5f8286097c1934b5b837606fc1684b578aa2202a5a8c5490ad12d360178d130f1116062c285809693005c01280ae967b33740854b379b620dba32dc041021511861c4838508c118160b180ae8c03181432d8600966716d44b04b0788ce2c1c2304b2f8b6a2252595c06b1c0d2c8e23988969643049416b4b1d835e36f258dc8d301f625c258bc6730cfa0c2430b492d822e04644964b0d881e15aa3ddc7bb00e127ce23989f2960f047c2234b0384be34ba580c11705752bfe24e84970292353257dc5dd08a12bce25b849c8f531ea46c78ddc95db0ea42c54aeb81e6065a573c12505a92b9600d807895c306142334ad9830a135a3e6c0f5088d057609d87cd1bb9056e0ad816d02b92b563468ad18342361a3d1c87701f6231a37bc6f70f451ac60348d2680eb1ac403a4ab980ca2ae2566c05315491b96290878f0dca14f2564c1a1157f0dbc10cc2190c052aee02e805b05ad0b8600782e083e3380408d81f095730b140f74ab18042029a553c5df0c052a9601880710d620e42550c4051a492a7e3da879a9537022c0554a9981de09a254ac3291bde052c0574a8d806a166c44548c580be0eea12ec59b01c209722eac5d507291f4649f834f11890dee1bd87d08f971a243e54a898a063742540c1a31aa129f62648de489bf00dc26f4a778a06388a3e2ce0f0f8926b607989ac8a671414299488d8066223230ec3630c3929d61af8ae694e3067c68a4a6f86be348a500c50b14011e26017878894cb06a46ab4a1f833a35da3c3c1b10f0d282e0628ce4940300dc1ca49ff802a005c43949fb8a060e424fcc507072520be2818037105d27ce2f98dd88577177c15d49ef897237324e9c1a909a5274629283ba9397018c0cb4415817a15dc20a40c1834a03040cb49c9860a07aa4e3c52103c1271600681f703e62cd24d6c18f130336941354969834204ca4b1c1bb070a14b4058492f91da276407d88a68aaf155c04b84c309760fca2c0c58109f9241625a83e51baa13540c18187093a19e421048e98b4a1732473c08b0439238e34886148f97128c3108ddd1be61f2c0b68db691bf069c1bc45cf8b4a173a3d8cdf50ed31da43d8488d8516072a299c2030395096e01a83930e661c04070825b1bf224ba26fc4d909be358c1c985331b1520be10081ca9017022c10d47c38a9e0f8a3ddc6b70e8d1ee602e80391a1d1ebe287804519bd1eb617881330d920dba369c0210022042a336c6d30cd9161e6e785868f4b104c02b478f8a42014c0fe81e08f13141468444838a9e0872240c483090233a2291c54f0acd079e28581e680af015c29183a48177011428780ba84eb139413a435b8a1e0d6a397c22901a60922170c019014d077e17081de8e0b00dc6c483948e0702f46d146ef8ee21cd2376c68f06d91b5e1c48d32807b00f46a543ef8a9a0fba360c639029e0ca235fc6890c42364a352c0691ae519d634c861a8c3b1a4c30e45d59b9e14f22e9c69b1a31136e23c8896889b17e4237443b8a9e15b21f8c54f0ad10f8611a8de8873717bc27e437d8aae0fca1abc51f00aa0e92199c51f0ba509c615f81ee84b30afc134420f8be637da0f3c0370399077601080ae836706746d94155820201bc0aa81b3167107465738788836700dc2858b23154a09fc10786db06f626ac58381d10365076e28685d4836700340d9836306ca0d9c4e589d3136209640ee41d1954a2c8c13f836506c20abc1898037001a17dc5a281f70a420e6c3be4155820201bc138815500de2c9413c800d06c60d941b389ab03a22c220aacaa7164a0acc0aa80e1006600340d9836306ca0d9c4d58b0904420c64151880b12ea258c5a681db010a1bbc0f34155954e0d8c0c4818f135619545848b5702d6088418c8155119d09c601b850b04e209bc6d7820e85471434203854d0ad9083e006836706c2072c0fb820f049109c61b182a3153e09e44e9831904e10a8e1b183610522274c4ec832f12e109c64d58a9a84331cbc3dd41d1863226b410c89c4820301bc5618abf06ca0d8408081d104ae0cb44f941d195860d8c1b089ff067a2602080c363158601bc55f8ac503a204044d58abb06320d944e2800d06ce26b410cc1d91231040655f8101152a086456082ab15c2141c020826f158619ec1b18675063209c406f82a3021605a432b8a0a85470d8c1b0863f15b205a4473834713fd09c618c859b04ba1c1438187010eca1bb43d285bb0c7a18fc56c81690546079c566825108fa122421e8ad0820309bc5618abf04e2054c01a80e102021afc36087010e7226ac55d831904ba136c1c942e5880a) (ReplayFast.packedGroup 6 0x2cf659e803b1ace2b8c2658a010e661cd435387550862034c03b84cb0992013402f83a316d5322e500873708612cf601d8a6d07ea0ff41fb8b8f16f205a42a6808d1a4a02a406280d9167931262658c48963f05a458b44b1963e12c41e74b1f87ea0ff464580ac8963142c01884c7072a1ce43c08b47069208841a58b1f0962357c645c169171d01ce29080530e6601cc66d8dde990315f46788de898ff12dc69d4c798b7e17142c0437d86ca17a43414097812e0df2632c06918c931de34f857d09aa061c2114c73802a008c0554c658a5a0eea4c8c99312de16d44c84c518bde119a2d5ca3513ba16d451945a78b56169c3414c4b8bd61a0c2d58468948329044f285b5147d31265008c47885e1cde3ab8736988316842cf8682987f066c1a7815886e30d141b840bd817a3412618c5e50bc613f25fec54f11cd2fc634e830911bd2f9634c8d470bc616fc30b4be1873e11425efc5dd08da180a3eac3a90faa2c1e0c8842295f704642368afa91c718b4314867708ee238c2e28b07075e02c2242c3a90c4d113e2bb835f098e1ca439687250ed629d436c8485089d18ae349862b0d0618b46904bd58b7e238a5e9c1c3044d2f3e294868296672ccc4af4bc9837608fa5dccd9f05ad018e03183b8976f068c1b846f98df208ca5d9c1a31af60352108c50d0422159a5d7c4f709d6159a4f1c9d512de260c1a0899293ab2ebc4ea834513c52ebe19e834b14212eb627284ef0acd2dce69d825280f7017c03d421984320dca5a8c19b069e05720b7c54b0acd05b618a82d282070cbc105868f0aea040c118816f02ea37b2081c6fb1a521c5c392831b02da35a207ec69b09ad0016081800501f92c061c28b5095e718b457942ed85da2c024fcc03113f114ce017853295cf1a6c5b946b18be62b9a240c52d0d610b6e2638480836f06dc16d4ba78caa0ad25d1c2fb05fa22fa5a8c52509f91d263a48ba316a2284a5d1c2fd060222925cdcc8d03ee318a5abc16917192d4617d88b4962f10146a446c9826a1b241b543cf8a1600dc1e74aed9996324c0fb8c6a95d32fc45fe81f71861039606d80e4952b023420380ae8f9b0a6c16b475b8f9a1d6c10181f5192d149e29381ea92d725ac6c44a7d926e252c17f887692f3097c44c496b9a6e35da2c5c58b16a1254e0428ae88f9b2edc5d381f717c91ef60d58d4e8efb19e433986568eb731e40fe8c4883cf079c28580371b5d1d662838c7a8e9321e44a982ff12711ace63981fd188d03962c980e48ba30ad415f82b28b9717442e58ba9173607ec5cf45cb8b9608040f98bb88b97172c5e745d18ba208140fc81ff189517462e88c4103fa31822e8c20303ea322a072c0e51b1a2d422e5c1f7175d0e060fb89c686ff16642cd8bc886a707d469941dd80260772072c50f0ac6359c2e5896b01ae03741e983cd01ca11dc58b824b047216246858be1172103964b580e50b12158c28783d3079a34342398b911a1503964b5850f079a0f4c23584e501ba2d5c06b8d6709ce034c6f585d10496162c1b48d4f0822105c5f082d9060603920dacc6f188a07f45d141b1978a07dc5d640e58cf219cc2e586571bd6143c2b18d6709d213fc31e826f096e1f345c682b304aa2bb418b8329152a04dc01580e506aa06d41a987210e3e1d6436f8433086207345d98bb51106268c4bc81b10f790d561aa8bd9174207dc5d8435586aa31a40fe8c4286ab07d41018c90836b06d45d984310eb61d543718735072a2f7c5d18785178106d65da82210362311c6228547010a0e4c1fb874907bd06c60da81fd00a631cc6378bf518ee0dfc042839301c63472072c1b101ca24320d8c35517b62f645d08bd517a62ec45df877d0a4206c41c085990a8e37f21aac35518860c3c63243558396344c370805303a60e4c64740e581ca1acc5d2835517451ace0e582210dc238845e040e5987e03946238c4506ab0fdc4a740e580a601c4359871f06aa21ec4ac8917125603940cc835f18a208ac53e4c3f8396344c11086e100a6388463f4be18cf219cc2e5865709da13ac27486811b56027c04c816902c60acc0cb80ef19b209b2198c3311b1d1ef634587bc97bb171c471496b9b1a164c2a4856901ba13945ab896b0ce6380a5abc23d049607ac1818d4e92d7164c2a485690b96359c4b58b17049608e42c489490a92349405d8bdd144125ae06e867312d613524a4c9491286109c4a0496b8b2615242b485cb09d2359c06e80d708f6343425b8b91171a1f3415a896b16ae28846b384b704a202ec4a28bdd97662f845dacbb503fa080c61f4bb598a607d46404bb397ba2ecc0fb8ba507ee2e8a5d9cbb507ee2eca5f0cbe103fa080c62383f718892f865f08c7307ee31ba5f0c1f5192208844c64bdd97ba0fdc5f0496b848216244b583129a67014c689c02f1a26072a03ac391006201d22d7c5af1a65239647288eb13060cdc4fe497f9a521c0a472c8e506860cc44bf48e591a20cbc4724d8f827206ca6c5c015004602ba67ec8ab19fa28ca3e6c6810f99362634783728e0b142c38240eb81d6042a54fca9f0b21361e3ce85909aef1a3c2c84d758b8e185a6b9c68f0b2234dc6b44b778416326a171c89916ee34ba15dc5df05c60aea65ecd7307fa0fe465e4d73998a0fdc65f43cb870a0e0c1e54d118cf2051c688832a95db344413645cf8a1a)) (q (ReplayFast.packedGroup 6 0x234563821f16aa020c5a583a10e8e1a9c35b878d1a0e29fc0178055040601c421685c28107020c53f8511158e131c1bd86db0dc21d743c18b3b0c7e1cc42578b5302a6114c27481dd1a990dee29982931675020e1e28082843f000c21c80ed099217e4237876f0ee61dc4353875d0eae1dfc3d383a10e622d2c5a9800316b20fe45a78251092a139c1fa8d25082e1444563808d14ce10e427484ff0996131c10f84af0c7a15ac2c6859508661a0c069845d0d71087e1fa8153095202bc2de8041052e2aa2076cb59098e13240768b550bf211bc3b9877f095618fc59d40ed96b2139c26584c7099203b45a98599086e1d7c3b087550e9a1dfc21784ab0b1a18f42b5840706f6087c5a740ed81da101c1c0c4df08e62882076cb4f0a222b1c27380ed15520dec0ab8b0a86f7239c6b78a2482af00cc26584c7010a0f743a886e30f0a2cea076cb4f09d2139c26584c701da0ba42238b4b1ade0e84473874316161d3404283dc800b101c04680aa800710e40ab8005000502a63ae8730800713fc288800307fa2b6c01b817f01aa02a45c240d5899217e406a8392815313fc01b877516f613a41748aaf052e0e4c39e86e3039614cc054417f806e2d941d086a706f502a60fb8a8b0f722bf2001c4e709fe132c263838d0e661cd43538cdb0e7e1d541d0842f01520f541ee83db0006002c040808509c205fc3628b0f04360f8c114838115e11b1627f877502f6139c37786c51626086c1f1822907022bda377cb1504360f8c114838115f11b1627484e705d2114c2218d6f043a2a7414b83cf0a72222a0bfc4cb09fe14441c687330d4e0e840bd84e7098e132456b8acb0f0e2af4229821d043635bc6738a4c8153144426380a915962d9450087390f0212ac31f8b3e815313fc0bd851102fe1bbc0548787080e1b123c3cad30e6233dc1c646c5898e00dc5008b1f0eea1ce406986c516f51bbe2638ad7170a280458f84070e72034c362c781095a054c05646b9838e353229dc2970a65137e2648a3a82ff131c5678b7114021ce43c084ab0c7e2d02054c45309d2139426484431a9a006c1df83e5147500160028157087213fc0bf87750e6200ac01880350ebe1aac3a0873907420e341fa83f70a2213b427584e714c629cc54b8acb159e017c0b4808d154200a407380a882ff10e40ab800509ce13fc26584c70a22103c56982e5159e0fdc0bd8ad702fe2b2c1d087430d4e1d3439983dd00060e520bfc4c908a628ea0bdc4c90bf20e3406ac6ef08dd00160ab843914ee0fdc1fa84ff006e1dd42738a870ad6163454980ad02a605a43c38297006e132c0b8817b02fe0e4c26f873d0e6a1b1437186a90eaa001444685330a7610cc06a85f90d712a4e2c684ff006e132c06984330eaa1cd41c94a8794ee0fdc1fa8a9309fe2adc27f80370eea139c1728b4301b60a4c5568a86956f00dc5a080db05262a14556cdaf0a652a4e27f80370eea13a45498b6d015a071c25d84469527139c1728d2119ae02b253bcb1f1892034c2c6840f118b15ac39bcd0d0159055e21c873702ad1e1e55582e51559001614b800482af13fc33584cb098e05dc0b8865f151e29dc5c583fd072212c4399873d0e721cd4069873f0dc61e043aa84ab095a10bc46285910c7e054c3d08799015a1b44379840702ae2dd43c383dd010a089253bc4ff00621dd45bf8a2514db132c2448b7507ee0e4439a8755086210bc069858d081e02b425d856a8e6f1cdc21c4a258996131c2648a2f148a293c498c3a908e60f2239bc4ff118a00dc3ba8737163e3124035866b02e205fc32f85910f421af635e80d48e6f0ff439b48c58a222b7a39bc3f70e6d1dd61c98cf70e611cde2738b8b16ea0b945bf4731898e13242cc84368963132c218843f8e6e0e32041c4e51262231402f8a6709da13ac0418d23018a02640d28d2c81071394498845316a6231404184c90b32131c21b87610e9a139c26583f5080e2d3c673880b043f0f6c06cc5471615020e06d8082815300e46908419011a12440cb80d90151037e2cc84c7099210fc06f80e3043e2aa2238cb2704262bba21cc47109622adc26384c90e622d8401a83fd07ee2e3c5bc854d05ca2e0c07184390d561ce464b83928e63143c23883f51ac9122e043808d084111c62388c8a8743132c26483a088e312c455b84cb099211c45c487310e721cd43ba875508de10bc5c985391ace2b8c5368a7688e312c455b803519e211c4399873d0d4e1b8c5c984cb0992359c571848b15260f145b5448b89622adc536853288e32e4c26584b1156e00d42388b89091613fc1ca87350eaa10c4069851115c628941e78a6d85222d1a512c20314492236100888c88e312c455b84cb09921cc439c87350eea1d542388431025e034c512c07d1525122e2588ab7006a132c263848b171e0e3c39987390e6a1cfc3c08755095a12ac217843102a618f42c680d3015a101c2b38b790a8a0f6a245c4b1156e32345c184cb1a0a1cd43aa842f0b1a29b426384c9081e2894511848b096e133422a8d510d0534162588ab7006a33c61ca8c978a062e4a646c035071e33dc26384c901c610e2258c4b1191702ec5b04b6b87422daa59ec69f09a12c7e2658c8a8963359c5718b3d1526132c58f8a010e7a1cd4371875508622e4c069820309621e2258fc3f716f20ff45c78041163d) (q (ReplayFast.packedGroup 6 0xe340c2818708ce19f42118a44871b135c338867308ce2c1c1c6439b868e06ca1c6c4cb098e291210cc41d083e19f4085c19108d103b60a78d8280031324085800108f228b2023c30906f10006085800b021613240bd890514760004076804704322d3c1fe8b7084330fdc1fc8b5882af2dd41fb8b5c81db03b408584b7087205ec00084c914aa294c2d982190782055a10cc41d19fe072e2be8869085a29420abc00708720f140ab8b5d14da2a3a076c0ed021711d4239800108d6001c00184cb098e072c2668a27145e20ec41e810b096a12dc1b08219083a115c1d9868306f718c431a84fc8433000c2be8d508397001c235847308ea34ec08540d58afa1082000c00101aa072c2398218821728cc33481710cbe22ac0858a0c84332884003800317160ff46678b5c839713245168479000234ec23580070cd205c432f84c914a6285c08588b882ff18b432b40d581aa0f94264817f0996290a0bfc0d507ca132c2398a2682170bfc10c40d581aa002a040c4c7145d0006003843902160204244800082f7132c2648a428003055c26584c916d22dfc0bf83c716ba141c3ba8731000205ea0bfcb7f02ae2da426584c9151e0154398817b8e8a0e8a0abc3c1078a2a3c5ae8b7f0062141c3ba40818102002a085c08101db13245164081810203562638473145d02062a680070872122424880810a0e03b41f684cf099a12e45bf810b000e2dfc5358387000603540ab8123032e106420d846918960e6a0abc4390a0e00ac3ba410b956600d43ba40ed8a9a12d46924081800e02041ff8b5c81ab0054013810a8103001c0018473072e2d7203fc235090100ce01f83d08017131c2648a4e800f001c1fa817f001600cc203840f000610e403f8b59169e132c26380d516160e9c3a7874b0f021d540e5407f881e2d642038b4f07ea132c263854509ea152c2a783db16161d3c3a586ab0f021d043aa8731095a0e842188b5302a62d2c069845305d2110c554815707d22b1c02180a68067101c207846b07ea10e428080030996131c1c684b10e661cf439c873501a61a9c3ae86e30f021d541d08731085e16340198b7116c62db425684ab08a6054c31e8567175a05bc27a83e30866110c54283e90a76029c0218ace8067132c21c8501071a1cd43aa842f0b1a1ce43c087330e7e000c26383db074e151406a8567163218f4255400b82fe001c21c83f50a02103c203807f02f6002c0218041158e00cc554407f8a02132c2638b5516de28941c68d6f0e661cfc1ee83a70102120c58a400b8a02132c0bd80ed169e2d643b787730e7e1d5c3bf83a70862002c58580d300fd072e21784ab0b1a18f42b3417f881a001a06ac4cb098e1324473880b1ade339c5268473145501fe0a9807e8153153427e4007800e011e0018d64800f02a421c800306f60ff41fb817f16e2072c2a78b410a022c440038b6d086e011c06a839316de1ccc35384450742114c5b14047806e00d45678047155510de5888501165233b42cd827d063210dc5b785f901da16e43b887a6886f13245018473140d001e3ba8731006e00d43b38acf15561c1c02380071651072e53485010ad215b4349863d0c9a2d040e585970b26169c6d28b6d087e2ca20e5c5690b2615b42b4869314d2140434181cb16da1dd40188037150a00f456741cb8ada132c1c484370396117422a85ef079220e427e41cb899613240e58a28886f0e2426384c9083a1084294845d031a13f4579885882ff14041c3854d04a234942b4856d0afa1a4c21b80150056010c020877502aa18ac23782e50b4e2b6c27e852902fd11be25b8b7a889b164c341443f84fa1cc42dd87650f550dee21c84cb06f610fc21880d30e6d10fe280843e886f2a540468b87015510ce1e2897c87c713d42a68b6d16c62dbc1748aaa86f710e428084cb0ad6163421f842e81530dec05443a78996131c0428547074d0dee00184cb098e072c2a284ef0a9615242a6854f169e2c2c04283a70e961d043aa83a116960dec6b18a2486f7132c0568b9101a634fc21983bf0b1a11cc13bc56b043f1a5470141cb8996131c26485690ada1a7c68680ad1c06382c23984b7149a094406fc57d1a7d02a66b38439158e036453f837b158e080c01784390a02132436d86e10dba1a9c35a86a907422d2c06f8b5501522d4c2298a230d4a2bbc29080530a7a10b403840a981521b6a06fc6e10eee03b421c40338a0200cc14b80ed0ede1de43b886a70dc61e9c1d0888d039609dc5a58b3103ee11c206cc0db00f9020e00d810a8017131c25640038a1e10e40018083043e2cec2888ac707ea0a4c0058a7f01b6132c26380ad1a0e05a4040808d01162aa45a78b0b0066151c3c28d01074d002e2888ac716ba139c27f84cb098e080c29986db0dba1cfc3ae86a901be2d3c005842d0a7a137429083a715de02141f18b0a80172d742888ac70a661b6c39f820309ce13fc26584c706a6344c577800b07c603641d3421f8106000c21c84e709fe14445638b3b0526103c21b821f1a1a08840568b0b01a6036c1f18a7f06a62bba21bc511158e2d7427384ff081e087c110856b161616340458deb07c6341c1148aef14fe07dc372421f899613244cc89891262265206fc4e705ca037c5a940ed89921132008c01100ed020e0018b5d00062d6421c84ff01da0fd41fc8b4f0a22) (ReplayFast.packedGroup 6 0x34a43cb859082e705cc44141718d4605c20b9c247117a00cc436834f0d0e22740d5887b048222240ec8575045e1bec69486f30f2e088c2c881c30a72225445f869d008d05c62508d18806705cc45e8243006622c40b888bf17e222544418d0d11820d2c08a887b111222740ec889510f6220c0e181cf1886103424087b9079a22aa0b9cd0d0b1a15ac0b888bf0d3a05cc25f8171117e1a7468c41719a7a05d4181889d0396090c0b841cb82ea22f4181889d06ee05c4120817390ba10b40b9417591063434460889506962cbc2fb82df10f6070c0e78c6a82e735144584171806622c40b88db5117905c616c8d0d11821a14444857510f6076429c81710df21642019c0331105045634e81ca806734f468688c110f60fd444481a705b200cc44a830317e2227445f81d90bbe1a140b988a102e20454389870d0e2205d43b687950dd61bfc05e8a6f046608b445b88bd0cc615c41048221046e37bc3608207117218dc45d811b0946190469085f917c210720bac70d0e221e5437f8233045a198c10486450d82128c45d41718bbe07640bc80b5057a217438882470f3a22f42ba817082e70ce4311820b02e605d40bc831b0e320af2019c3771a1a230443d88890696070c01988a10c46082c11186f10e2a0c6c09e8a65117500ce43d8d0d11820d2c137837707ea069c3f48143039e15ac2c98275048e369c42e8429116e22ac26d8c811b7e00cc45f832304e216d4576408f811e337211bc1a7164622aa08ac14305720af412a8115064e0c8c6f88637046d05ce19c820b0c4608b437e86fb0e1e1c5c0b982bc8737355c15c438d871a233c45a438d85e60bfc44943198342370a152c54d07e506a627c84ed0ad90626281875882f70f5c3e54149837a2f22089c11300de2c944d58b0906322ce2089c149001a0d8c1b38113054905261b2836312ea044e59c8d67158a08844d58b088153148429e401180320042005c1a9112d000e0a281a9097205aa000c4c90996002c0008a2708e6290a000c00b0996131c52280030002044c27880a9030a002c26581491ac2289a0a4c00b02f5044e00584cb0992044c0a48a42829b12e44e941498002167c2d185a109ea002c232818b093e2a8424d41138016132c42484c9099600040058113071205341bd814909f9053634a84b709a1052626484cb0002002c05481890b9a1a6c2a486830bce290a089c0a90306044c2e683a11485044e25b81128153135c26980fd0ca21732040c14d0291002e00080a90d2a1a6c005869f120a2a0a005c0010a1a02a434a80810bee002c2e68000810302a404084c709921a6c53040818152131c34d8081072e28da085c1ad09a50206054869b098e11cc51b400b871a002c054838d0002168c33986710102042a1c6c0a90cde19cc00085a307020f94274869f0d2a38421c0c41d07461082085c10b0845078e286856483970c1c46f41718a721642054c1710152128400085b10cd21994263865f0992293c48284b7147629540e58a51085a190451688690f8e2b9c70187b51172294c23585ff060225620e5c0010afa14342648171098e293c48280a9096e213451680331882062426d81ca806715f428685cd08f2136c0c3803308420eac003417183c6135c0c281871ada33cc69a80a90942131c4778a2f141a12dc0b88a3483c7131c2398a2f08ea11cc23580a9094200042d886690cca197c53284b711de22ac5198a3503c60c044a241e38bfe1ecc3ca8643069e26320e5c1e3000102a62688d19039611cc43284d5030e072c05484d108e606240c18001098e28bc4828dd7070220ec2168a310a1a15f41cd41cb898e13245278d19120a0e340e584de871b132443441cb89aa060c6eb8189030e0004264842d109a2944516857d18ee14346208d7f084106461818d3c82ef16842d18cd4829f053c31c832682af062426a403380660f22054c5850766108a003c3870a1a02a2001c50d0003055c000800709ae06240c38185071a134425a8e030396000c1ce8177108e21140c8439d8fc61f840c8c191073619f42c0844108c90e6e1bd8683084217ac1f584fc82ef055c000800709ae061c1c684d1096e128467981cb1a6a10b40bb839b02e229746e58a34873728346e58a1882ef23bc6e588fc82e305dc32f839a82af0e34000800709a212dc2508cf31a6a132c0bb865f142a292c1cd88f8800f072c1c680010006132c338866f0d3e11840ab839d000e134c0c18185035a127424d8d6108822124523886709fa10b41f38a38800f00041c681570d2a1a7c69a80070cd6132c0b884b9142a292c52388f9068e35ca1cec1570996289a1cbc6730ce21f520c8c4f109e60ecc0c8415780061a7c1c689050d2a38440018007071a072c3398905083a0ea41cb81571441072e26481cb073a1a6c529439d871a000426884b7094233cc69a81770cbe132447d8a550736285a0e5c4cb0992290c1c689050396000400184c914760e7434f869514a210b44348e111a7d0e762648d35142e05dc0b8865f09a233cc25084b711f6295445c834705fe2cda0e5c38d0002132433984d11c0612d451d81cb02f500ce019839c8293052401441918b02107421183eb0322314427e43a3831a106424f43a181fa179c466436f9b220dba040c3a901010e3600580010102132c263838d075229121c6c4cb098e))))) (q (q (q (ReplayFast.packedGroup 6 0xe141c38425083e2064059835f04310096012885708c6054c26083fe883b04ec2528343036500961fa8025002e10742178831048e02aa217c0af1046083c42a8685083a10bc425843108521f8a218c359085e212c1c4838701da21442518621098e091440c85770db21f0422f8ddc883b214c1c28387084e11fa057c41d015e0fd427584f70ad9107642380af08361fe40578857070e0e2420e84a1094e21446eb8497030619bc26a441d88621faa10cc385070e0e244828219083a119c2b88ce888630cec42a86850272205421888190366095a218c419033204e46ce871d0da229d461f884b08621f8a24ac539157d12260d08d88841f21541c28389041d11fe4258cff085a1f8a057c025002e343423880ae841f17742ef820e88e3009400b8d0d1b1a029a17ac2f5060227b2237c6a111bd119e26484c710b5118e1fa8b4888c314e45ef41d18aee074222ac34702e11106220883d08aa2154235846088831104427446195ce10da22fc3451029115623687ea888311ac2308671070a0e2456c8462887f17a4168443982860c8a0b9c25f05a20b3c33b817287970f2c41e41c98a160722219c47f017110c61c2838719fd10be1c283870841095e12b82411061095e2178433086210e211bc257046d10e61218baf048610e4212843f08821fda221c2c703dd110621587fe887f009400b84c3015510c60a9843082bb0d3c0ae4439884a009400b87df04861f9405384bf084e1f7221bcd5d079510ce69d842e8863009400b80a6885f0e0c1c28d5d079a20aa212c589070a0e1c067842487ff0ffc3fc44218afa10721ffcd0d07fe106c42343ff9a1a0ffc3f18dcd085a214a20dcdb5175d10661c28389022e046410743ff89d613dc051856c841f207c107884e87f3309c615847f185109f6286856884f709ec149823684f709ec5fb827d17d509ee13d829518b50fb6329864d0d050fae12f831487d306b407e43e78a92152c34143e585f2246a155c2ab06290f662738af4823f051431d40f5823e03d41ec84d687c71a6c67943dd8cfa19cc30d43db8b7e171427e43d98ce211921ebc5e70be60c421d9c21b042e155419343a78d5202a21d1c40707b10e865fa827b18b10e7628185210ba90e6e28688e886f300cc453434d8a16388a18dc57d1a150b7e34d84751c050b76484886300da220215ec5f316410ae62c389fa8533154c24783f284af0a041498297181908de11b827f052232b211bcc2f04f23042118c6bd0e590576253815c845b0c0c0f741f19b4a09b20eac23b1a4d072e22f83be833706940b5417383160c9a0b8c6890276129c0d940478bda0b5416b8261062900ce02388bd006622fc0d784db1155011e0238882823711e469a4047808e23043438170808f06bc0238dbd1161011e023842d10b900ce0b9803318fe22ea019c03310da04ec0b986970002011c42e803310da220c0cd81af1a7636f425088b1085a22ac45e8b23048622e443d888906be02d408d815906920de444a82d9060622740ec81f08237011c42e81af02e636f4458842d117a090c44480b506be22ac59188b90bba21ec21488b70afa34d42358001110600cc436819b0d9a1b2c36787b51a521ab42b7811b0f6e22740e5822d046219740ba41cb8d2e082410588a10c5e187419282c306f105d60fc81fd0c0505ce000804710ba00cc436888303362304342834f02e222f4121888906be06bc69d84a111562c8c0b988b9116e17742bb8429116212d445d813b0c4219b40ac4173910623043428171117a15f469d84a1035e090c023885d006621b40cd8b2302e610840c68c811b022d4445088bb01da18e4222832a82e7220c460868502e222f4121803310da05cc09c813b114222ec1f683eb04361b020b9c3d51a761284023885d006621b4441834f03360564365877b1ae222ec25a80ac82e3011c42e803310da10b421588b1116e24140b88b51117505c62508d3a808f220c1208047117e05cc104803310da222410588a1048e1b0445e88bb0d1615d40ba81cb118205c41a78ddd10f61f2429c8d868397091c45e8575008e22fc3458173041206ac4bc88991a9e227412a82d910f607642ef85390572361c3884175848e22f402388bf006621b444a834910f6070c29c81cf18d1011e0d5869d008e090443d889502ea230444181c3006621b41a48173041206ac444820b1142276c44c8d4f028e0c1c134889d09e213a40ec81eb03aa310a0bac88302ea21ec44a81c3006621b41a681cb0d0e2254019886d069a05c40b982091c1a377445086c1117508ce34e822383560de20e5c6f50f9105ce44182411112091c45e8575044623043438173006621b41a78d3d06060c1c44a88bf10f6070c29c81ca844709040b981ab04460c1c6a74223917e091c45e888302e621ec44485750d1614e4019886d0356353c18188950692070c0e5c2230dee16420b9c17302eb091c45e417382e623044418697113a06ac019886d06c205d4023889510f60d2416e81c30466072c2ec85e111721fa43f588ab08ee238c341861517aa31e42d885c5116e0a642c1870912fe2222119c6970356011c44a825504ae22846978899012609046f441cb82e623040ba887b113a1a5c0d58047112a0b740e582411111072e2ba81d9073608ba0bac8bf0d162274120888910f615d40ec8539045e) (ReplayFast.packedGroup 6 0x15922e4c5a71a9916f624383bc8b7733440f445b98b0e1a0a1eec305095a185a09fc09f027d083e10783dd095a0c2a059c5e9060a02ca0f7cd5503dd16de3418d550b0e07ba2dac2c70d0516ce2a585b18c660a022cecda90bde0a022cbc57f045200741b3855d09f9161e2f885ed05011276040849c8b0b115c4f845838c12183c34145818bea1a0a2b7c54f0501159601081268aa7182c30986828a8f0f6c1c345458ada18a41404543883e185a2a0ccaf07ee32ca295c3e707da15b222cc3cd08b20f4a1d9c08b0765110e2888522859714ac221418d83ae00346d282cb07ce0a02044c0890c0904fe0f7813f0542065a0b5c18d030e05aa29fc6770cde185a27cc53f09f223aa29fc345068623d20b3c16702c6065a29dc53b068a0d0c480453b943a0d3c47645258fa20d0c1a288ca81db14340764507996e0a5c60944fd883e0c8a27dc64f1881127e2fc849f13f113e61a78a1089ef140c2ea44f39572349c6f88b9089db014c29086d4851f0a3c63544eb99c202aa273c3f7079d002628183f7082600241ca44e18cea1864286841e88ff037406b81968893006c224437b86f6125a1f9c0ef024d052e6d28268828f052c0a38028812b02541f940c181822e4211bc23708fe2fba26fc0c7047d10ce573831287f70fec21944dd819e339226dc539060218021efc4dd07bd136601c80db113e02aa265c6dd0d52170a263c021043901ce03989fa898708fc124438d871a284c45282f913ad130627a84e90ad103fe00780fe897f12dc68c417185fa14e40b841b9938a06e2258c00d168a07dc561444d8b2a1132257c55b0abe0a02256c5c90b820a02255c24705cd1296360826c893f1ce439a878b0d5216da243c0671395040e5af825f0542040a23fcc6b0506315a238c689068a1ea2233c48119ce3192232c4031a4a139c66744638112334a22fc54309b215021edc525179d005e00b83da86f7005c1bd4081802e0202217c0171a5904fe00b813e884b005c5f2441f802e30c220cc0171b090ffe00b8580817f005c05f43d5802e160a1e5c0170f7d0e1e00b8d46864b005c4394323802e34e2058c01701610a8600b8cd88247005c0914029802e00a2140c01709f906de60f81f717d90386070859b036d06c65da81b11739072e0d086c883930af418941b9801a2b740fd8ac08353063c341407383f201ca0c4c0370391056e29481ca8293142c0c440c7802e08a400e80c6827b0bfc564413984062d32081c67705ad00560818d0d0029040e00a83ff1b1a362a053c4d5030a0b5a00ac01d0452107c12480150942382c011c4ed09f2159a00ac1a9002a13b427c8db50acd005619181490832204c00e8023002a040c3f7820b014e036c212842f0fd9040e19181490832204c20f801d037a040c410820b0272367464f871d0e361c5436886ff0f8230fc1e587d9106a04f422f41039026007420c8a1f0e4a1c9c38a8d9d0f2a1cb43688103029210641c385b106460a040ad881a8207040c25a81a8827b005458b80de8207107c409841902920c8c192801d0fe21fec3f7862104160a8409e81030e3a1c6c38a87fd0e461bfc39284870e0606e41ea80df0fe90c961918419083e0c9441988250d120cc2192c32302921064409841f003a188409d83251042082c6ce871d0e361c5436887230dfe1f0461f848707961f641ea883501be117e381882c864b04ec0a484190d1206ca191c1bf037a0c8c0a18d8b03060c943378db882931064409841f037e06f41a2834f029210e43f844199026107c0df81bd106e10641978343104e10e440044199012117c20c87e688bf007420f872e83731a245db8a1f0fad056e0df81b902b60e1c07c8dfa88831d344a944318bba125220fc4ed09f2107c1238566885f06e40dd81bd18fa07d46274425803a06f419c820b177d107e0118015014e0074114824d1b6a31ca0b8cd771a6e1bb200ec81709da13e420f8171003a36342b3441b857a11ea0a4c80d106e0ce4410401d803a205c3518148804f12f45b9401d902e107c2188425004e11e40df81b9037606f400e8d3b09aa06140c38bb90626172c402401d883e205c2188425004e007420d84f308e610ba0a4c41f02e2094a013c41b09f6009c00e84f309a2135c1e884b5030a061c1df8447029219f423244379a6a094a218c41b02e220e43ed842b108105c620d84fb09da13e40dd84f3037a090c122857f0d3e36d411f81871b7a135425a84250862203c3f9883f1052210c1a7817088631a7c26a801d09e62c8c217c3bf08120f32212c01d002a01da20fc81718e613e427682450ad1106e067858902910a060df81b91992319c1408ca8883306e40dd80db06a90ffe0118015014d0f2e3438e0c8713074430c85e906150e1e32486590c8d0e16285835287070c9c191855510150dfe5ef876915f5095e303860d0d050866290850503ee14fa107c67d0ce6185203cc5e50a5d00961bf8bcb0b3a2f8a00fc2470625005e012801f002e083c1e583e9086e01e2107c02508f220f20e8c6990c2903b632a856c81671a446ba40af8bd20b52012c0af08e2009442340af90ae0094423800108361fe441e8389070e02bc41180ed10a204ec31088550d0a083c012884708820e0c1c287eb08320664059884b03a2206412b834705fe366c56a41d186be0742059c1990832)) (q (ReplayFast.packedGroup 6 0x15f41d58dbf003e0474021848b0051007e06f824706260d9418a8015003e011c33b8113095e1534288856c82f7091c122801703ae1204505898b1102260c0bd8964837309bc1aa8517054e0a6c320419595ce005c4c64193889a0f9c286864b0ad905f62bc857b041d05ee0d080bd1a560daa0a0c0171219047e08f898705f6221208fc2fd060221fa006c00d1aa9044e34985471415040630c8e0a818311ac70440179ace005a058c61b11460bf4457408197a207f46474017802e103c705406f8102126200bc0bb002d019e3168221176a2f0a032c33711b5005e00b83650b26005403285590aba161c3344065802e0d9406d8245048e09d4033806f1bd6037408080650b961ac44a68937122a250434480b114160e8c4a18cbd0aee05ec250894702fa1b0449940b18b7a0ef41db8b9101be05141284065848a349c03280c101622e42037c067002e036c122824705b237ac037810106aa253449b891512821a241b687270de61e54112820b12661b045c08946820318c44ea833904be0e0a037c0d701ba093c13a83650b2a09141638ab91a4e13cc22683e708fe047c5c84067802a005c06d8067048e0f3412284810b960d9403785250132027c150847f0163058c705406f802a165400b8275049e036c033806f079a091424086b10032164c05881130132027c08086770831044e1278de1048a09d424080170d62006406d85cb06ca16542c98b9103ba0efc06f82510d82260465189ed1226247c48c88c3124a1a1410584a9028104061b280150132027c6f782a1059e26b423f40b1802a165400b8275049e036c033806f079a091424083650cd60ad41588463008211fc166863e80df0d942f483dd03b6185a033cae7048e0c5403780d701ba091406d83cd090209d400b83650b2a164c00a844d07ce15b403380b100820a7416b82bd09160efa058c01706ca11342ca83e70ada143412782b30582097c23f865f0c7501be1238ae7062a093c00b836505920b0c23f84630cd60aca00bc0b100de156400b80db0b2a091412380151bd6226c0898331020218043268e0a8203226c4948937122a21dc4a581a10d1a0dcc394870f05da09541718639126502c600b87af048e0c4c037830b0b8e165412280b103ae27240f4800d1aaa006c03280c1124e02fe23182b28163091403785930ab200542ae82470626107c30e8d9706162f74235826f05b2005c06980b1126624a449b891510ee082c1978647189e32741c28c7c816301bc00b80db048e0d5468688e480df005c3d780db048a09d40f5806f0b96005c123858d01a6253449b889b068a32bc5e68c5d196a142c31b406f802e036c123801501a60c2c137806f031e19ec0c9800d0f5e04040ca80bf06a629ea037c275048e0c4c12281eb002e164c70485530c3e091c70584a1016201bc0aac94d068a24da058c0db048e0d545068345146901be4a68877126e06846ca40258c1212b200bc0b11356005c089824715ce0b9a00bc06f01b602c42ca824701a6009427885590cf6091c00a8313002e02ec32b8b5702a901be05d806e82272cb45828221158101be05880d3048e036c1278025037200342ca858d022606540aa8101061a01bc2558a7909da2cd2037c24f001a19fc30b81db171a09bc0b4835308960f3a012c313061609bc05d85f7001a0f4c1e68113032a0554080806f0c220c341748353152200944454425864203cc13640b1817602c21c3c32f06862362198c55d0ab2165420f85430c961132058c3310866036c2c98245048e00541e684810b96109425580b10a5219a2058c55d0ab216542c9801509fa02c41c386830b5231046d482e31946006448c891b122618e61978b76884b15742ac8595084a150c32583da8663036c2ca8275049e0cc4287856d07ce18e41e88ae708e617d231cc6390663036c1e983cd15ce11cc06b80dd049e09d42ca85930bea0f9c226856d00ce0efc06f848b0532382a033c06701822e446f883308867091c219466b8a1a173216bc365054200a40cb80f305ad19a61f68e0a8ccb0f1403c44fd8aba15642ca8593002a13f4058838706261a0c2d4859f0561197e2498e0a8cbb143417a43dd8bd20f9c1ee4647822e072a256c3e709590cc60a28d4085ef1a341984019990237a400c83be85eb31042e642ef85ea191c17782f71151191e32389ec8cb3322462f81f7197119460fd8201188919260f98c988c8f0c0417e888e8c870d8c0cb46418c82190c0fe8c8f17f632145468c928c8733046658cab151a30b2320cbdb17a22e5c5468bc68c7f1ac416a841900ce023406f83be8c730f04704401f8f9a007a31bcc870c6e32ba1f5c2d507d60b5a31bc03109d918d616283128c6313e40a1833889db07f4276462d8d662e92315c28d069918a628581f51599116e23f845b0592049a311c47f0c430a84189415b81ba11fc243815a8c370c0417d8a0e8c33101406f461385ce1ac423d46058be6049416a829b05790bce438887505e621f2300c5cb037235540f540bf867202fc19343398c02284419c89fc8c030d141978a04817f275427c8263034a027c05f8df08bff0fdc27b45ef9882369415945ed8ab2157405885b88bd7161c16b45e18d16180a231c04108c516c61b186831a3616c22ecc41f0c2910be04c842e8bab0f9c31d43d98a1a0f642b345658032) (q (ReplayFast.packedGroup 6 0x157c00a869f0ab6150c2b0836f06ca10fc05785a5030a06e419281db09aa01e41ed817305450dbe13f8d3d067a226c080433d88f20f4a16ac457070509fe005810104fe34f4309427f9ace002c080801708e60f3416a80ad1a1a37340b48d3d04fe0bba16ac0171b6a157c20782e11a760c6c16a415584520cf2080c36f08320fd434f8017015a29946868dcd19e609440b48d3d0a8204040aa8908820334f40568d0d08f2359c13f810086df106400b858d06de02b468684251a7a112a022c4f900890dbe2078d3b1b6a158420c858d121a1494212433d9a7a031a16ac2e706ca0bbc34f801507ea15842ad836f0592161c6d2825f0c760b5425a89d082030cf44818101120d0f9618f83e486df00543a482e70ab60dba20ccd670b9502460488196832b13ec32583db03290cf620c893f067a2492225c90b12720d144aa44338a5e16c2212ccb5179a32bc6438031073910661a58345123510564ac887b08da257a09ac13517460de41808a1a881709ac11b43e58aaa18ea1eec46d11f50ede205856a8757028c2b5400b8016087c00b856b00160e260d6840f09a5002e1c48d3d0016094a1cdc3e70be60efa1c4cd3d04a616542688387881e02b21c2c3f50ad5033e2c480cf047d0e0e34183db0be9020e007808286df161c168432d818e094c061823e855700c401a8b94854f22b429c88ae81d303f4073c65b0da603a4073847f1ba50a6e575826c82a30c740a8428184861202125c0d70f9d092611c8cde83cb0ffc69f40fd86c203f20e8c50718b9064e575826a82fb19bc68c405d807a017407ec367018f092c124405d80ba0362060c4f50535017e493865680bb03f402f833f002e092402e82ab062a0c4c2bf850d0b2a31040c9857f002a156c0dc858703ca14ba02ec6110c120f2401f851300ee01742e085a50659017603b805d048a031c00a83d50b0608fc2aa80c081fb03f418a833f08f20e22081c0390f72137a07ec33f01fa0c4c06d8245002200542c9824900721ee46f180c7047e040c5fe40fd81b6017c182847901fa1a6c0c38253002a07440be82a70792178c2f2850f0f8a0a042a784c286db15841294353807605940b08cea84f7285c50d846d06f1092e00b824a846f09ec11b43478a7626944c2834711a50d061078c6880bf017c19fc0db04a50ce604b8ce680bf017c00b803900ed064e2ca850d0bde064c17a85f103290cde67389f0865f096c2b5430b862a0c2c34d85e90c2903be07980ef0c86099a179c9ed123a14e44f042ef85de0bcc19782ff119d0cbe1f2893c83df0df40f7432d95760c2a186c5550aa2160a17ec65507b10ba61b285e907cd0b8e3318d9485af1a442a14045808a260a164c3650b710aa614c8682854f19dc3378614854712d46a140c1802a01dc0608280817b1a4405e40258c1e009214dc4e90acd09fe15a839b055d02c60588a7c84b7143432783e70ad1091e51f894f0a7228f208fc587023d09160098d58841f083c1488279181d083e655827f18590816251847083f30cb419e838683b315642cb41d78d2a12fa0dcc015095d06a62d68424832b15742ac8015050100360eb800c831f005c124417583421eb209ec2910526308209ac95f12760bfc43d411f96b6106208ec68906dd044e1fb8a4082030d0448840df8b3a1a0a05ec41f0bb2192c34140818b460aca00fc1450101005e00b801f1219022624083cc803f005c4c68247002e261400b824715ce047c704847308d61a7c00f8015048a065404484bf01be068408089a30d1a259c4cd83730e4a34a405e81d9022623544bd833f026a25ca089c1a10d1a0dcc08c85dd089e267a080cd8d0d3e12fc09e40df802e220a044c195002e091c573811f1c1211cc2358101003e09140448113023a063c0d0811906e61ca439286c70f6a34a44b480f91636037c4d1899b12ce17740ba80bc81bf037c1518d670569065600b824715ce047c0808245170e36d44f780db022604f444181a106e61cb439287531a52266c4b380bd03ae172c28b83cd073e2df420a4101802e263408081ad164504060ca81011a29063e46a8347134d040606d8101028302ec1e64101848e06541898365002a0c547058141020204d42078b9104ea0efa080ce091c16037c6df8101027a123c0ee849108b611320bdc105020e00a20a0c099013e058c311413d81be15f424582a4826b1a7c705836501ca17b42f883ec823b02240d0811306e61ca4363813502322672089c68d0d1226a2060c05d00f10226443834710d502060c781a902861752022c993068e234200fc14101b6007c122858d01a6020400f8247002e16340698983008a220417d817a8103011424083cd0a2e011e023808118d207fc5ec4081840208145d04047996a31741018bcc808b172c28b8045008e2f640fc8c90808f08140fd8bb0808b32d46578bcd0a0618da00fc195048e0c541378313003e036c16c801702f60d5428b82a70c0a0a6c15480c1131e06e44c188810bba0464346836d027a072c39480810a6e07f43878c9317f632142cd825a803f036c0ca801f079a145c1aa84b1048e18d41e6847f1c16010e022840b0111007e12280db032a12041aa82450902091c18983150c0a007c0218121077e139468f4043848e0c5414d824509020c4c3028e05077e003c6a5401f848e0c4c1228481002a) (ReplayFast.packedGroup 6 0x58600b816086bb177423a43298a1a0fc46c6852285ab153416a41f1832e0ca40f8868286a70edc0854351919203ec491423d8cf2199439d400d8cee19c4006823c8683182c23d433d8ce20b0c015433b881e0ac632a80ed049e09d42a4833b06b903ae15a82b1008205a4075433b8a1a0c6c12b433990ca28842148a26864f33cc1c343238d3e33cc00b8386819303241f7431b8a9615120b7c50d02de2d9c2c183d885ab143c20085688497141410184cb0f110446137823704960442166c307018d0af618a8b030625085e10e821709de15441b3832284b719f4340825b0ef90a4e34c82a282130d84020810883e30b340f8428b85160a4a15dc01700f90ade17d83728553068423685dd05fe0ada151c6170bc617940dc429388e60ea41cb845708450a2e1d486730cfa11cc570427d8a9a09f2141cd3b02d20d84073426782d2039a132c04103560d846e2426187da112a12ec28304b9017e02f82b2847b0b1c0f542318146039a107c62917f505862b4854d03c903be13280ef028618cc0b0832883b7076c63a829517e5076e1498291186d07360458dc08393344401441a7877611cc1df41a39342109c4cd41758d1e05d20cacda507ca1a0a0c9c449077d041e083891c831f0f6c1de4183918e23cc29c88f082cb116c4a2416190160ecc27a80ee82a7076c4644151837601a4014414b802a0a2a08ec51107e1044e11e85b4820f24241a488c6820b07cc64a40df841e0e841a040d18d4a08fc0678ce28127024c0a840ab883610fc13f4065846e0c9c03240a78a1e0fc2048c6c70ed635e45958afa810f345c161814e81070d1408e402b86c6052a007c00f0056046c02e402b867a003e14285930b2a03f4007802b0caa06541e68d3b00b900ae00780fd0b2a197200fc0fd01bd003e00785610e6d00660d18230801f003c02e80111b76341a007c3cd001e0c54350801f048612042c981a706c20c4400c85f3075211641d882bd0d0636940c9808701a1006600f8db5079a003c18a801f048612042c981cf073e163416c8275003227bc07f8251077e122c055802b0122248c599808312c20d2c6658c93198e330c29085fe810721bc4d189110106243a048c3550122106c316827f022606d2048c971008e2792041c68508e1011e03383f70671007e0078315070e34ea007c00f1b9a011c007801f06260d941e983cd002a02b42ad855f0b0e020c34f847309aa029c0c1818704c2097c22281b916020f6c0c7863b047e273424c4083803e0c4c6b385d0801f103c00f831306ca0f3413a800f1ace020c15982c304be27bc2ca8593089a3504295408386260d940828107010607241e5826681070c4c1b2816502c2121c1df89ef018e10640fc400f84ea007c189836507a60f34007808305860b042628473099e031c2268d310675020e13a8365056611cc26286d301060c6c1df814f0906031c67380cf058e0aa2007c24f06ca0f4c1e68d4b0a22004c4ff856d0a9a152c262869f08e6003c2e48380803f007c69d4047815e196a00fc40f079a0f4c1b086a10606093c2c982d50ada144427f824306ea09d42eb846b073e163416c80ad02a611cc4f782a30bea0e0c00c8091003e18ec243831708720efc12a829d07e61044275802b008e00cc4af892b12b224b415d404786d209bc02381cd00ce0ce41fb8c47071d0ce60da8221077107361a887210e3e1b0c0e986df072607345748cf918d90b562a582d507cd003e1b282751a961444007839b0ad901be037863a851f2e5c616820317dd029e053831283c72a0c0f1860d0c0e0f9a124c36504910a3600b8568819b03341d642898d120dc2143c1bd0add04fe0d2813e84931a4c2f6418d837e0632070c28301c1056e33f815a845b09240ab4047879a0d54023806904590a164628dbb04a50446057811084cf0d4c22c8ca682af055c34141f98672033a048c0910aca0a92079c26904ce03cc4ed406583f2273c032896c82ff1a5425b817e812b23744b889eb13ca27644f4868f0839024604a80910549043e02081c7021d04f609e81d1850a07441478bee83a30a241438bf6827b074409e8c63052a2fb2044c0890b950a2e2d98328850b0a2c142828d185d0996575826488eb14e41b742979856319c14b8cc888e311b42ee81190f621142231c25909e209c2198c01315c90526198814918e21404637436386c6099222dca310a7228ca22bc18709ad113e25d825088971a5468c417382e621b2185c31508f20c2a154c4cd05510cde19b83cc8547111415182b2888f329c041442588a627c220dc41b084910fe14a8bf4884b0a4c5f381f51931106e149820303ee2eea064c42301920a920f8caeb03e110661b2823b058a329a1eec47506290ee65da8bc086df1a2c54f85e08677124c0cb432188360c4a0e4c29d03910b262eb81ed0591064e0cb832103250cc60a485090a0a333218fc47908ea0ee2174ca3511de129c51742a38b4e354a036c8ab128a01b443241a99c3e07ac2dd81a9001909fe5d58c7b03fa31320edc961067624d20b9c3dd11fd02562a6809481df03bc13440818b5e020422341578aaa0c7c26381f0820300d40188b96815f004c558407984fe01e4057869f002a15642ae8543066203b40ab40af9a7a1a7c13f8079067a0404057850d0c2e17a444d40af8ada0ba444d407984fe)))) (q (q (ReplayFast.packedGroup 6 0x2e5c1c8873d0dc6034c0048d6717de0a3c299849f00ea2a9449c895100a205d209fc00f184604fc0c8c3f7184d04fe00b83f50ad60ff461584b704a1023e07e808e82371a1c464824111a6046c46b85910f2e06ec1a58d3d11ba0c240c888ff027e23820ddc8c902361a1c2c887990f2a34ec2508d3508d621b43228661037623fc57388ee83770c0423a411b8a7223bc08d88fe836f005c47e88ff119214e443683010d1623b40d081230e521ed40db86030cce25aa0dbc86d11920c0400b88fd0a721a2c09187290f6a2f7c47d81a108d6380c477839711f215cc4b541a581fa19540f141a3863225a20c4c50d09c20c9412b416d836e2fe20afc2cd03d1056e00b80ac82a3005c51840bf83fa0e7204bc2c50b75017e1bb805f011b103c68c405f80be02346b3801506c20a0c69a8d3b06760aca02fc0170d760904046830303d60d842b584c11ace036c06b801b06ee06ac14e829f15d60a6c02f84a5124e276c6f78043012e34d405f8948811b34ec6e38361002e09042c5856b0d76036c69a8d3b1a1a098432680bf07ae023209fcd290e160baa09cc09902be0a8423f412d81fa099a091c1a1056d048633e833c80c301840ea401b802e006a08ec1bb0591029e0d2842e811f023c10d409784a2025c00b80dd003606c41aa822100ce06d41fb8251002e1aec2b58d0d0d2a135c47b8a21069202fc05389e4812f005c2b580dd0d2a13540eb865504a2025c1aa841b132e25c40d180a781ca34fa04bc0170ad6075c12880bb036a18b41fb8996811b34d42a9847a8037006c1c48277003737ac08e8241011a017409186bb014e006c11a823906ce034404b80bf062609841618320817f0f34049cb91034d023609180a7003637ac11c80c306ce034409081ad012e2bac04680db04c2075c1e6809302b5023608e847b1bd608e400d8123012e047405f823506ce1ac404641219bd608d409681210d62048c35d80a7023a006c11c8097077e014c23d412d8246047405f801b1bd608e41b38097011b130435d82610cee02344a440979a7e075c04b41239b1a006a08ec01b0652153c0de811d0246158c16b4123803602fc6f582350246075c0fc412388f2252208ec01b1bd608e41b38553020b193422540bf97fa036c00d8deb046a090411c8367065218bc0828d8d023a172c1898315057a097c05f41058a9e06f42a985cb0a220b5a073caa705d9006e2b5840f0ad606b4291850f175a110c6f5823504820d9c06883291a32174c5fe8671042a036c050840719ce35bc0738105079a069c00d8487068e024c1aa81110566248a082c0e7037a11ec091847f07d60c7418982e7055e0e0a068cd0d075502a63de80c6811b1a542398580810b143c16a81e480ff041463740658d3e14ac26a40578072036c002405381b60f32004cd67017630cc06880530012015a029c0bb18662fdc5cc812d184207fc0298065017630cc06883f507ee0ff42b58c371876113c0564065827a0f3a029cb9900a6034c0424053987a2e645fb812d184207fc05d8c33156a014c1e684810bae07b4296807f00d208ec12080dd00ca026c05080a915d60542032cc21017630cc5fb806510f20f3c178893880cb03442b581bb017630cc55a83f707fa30dc61d808d04a22e9c14c8653027e124461781f100c904b65cc80bb1866034455a8c3d00a6080c3e18c090272034c04283cd0902175c10981ed04820b1c054856b025a0fb438283fd187502a61e983f5080e0f3c19b826f08ee05b2042c0d1010a02a209cc0bb001e0622096c07f02723022068c12d1732034461e82031ace2fda068cc3d025a2e642c68d6717ee014c28287c318120704068853d0f261b8c09c878881a330f40968b991ace2fdc02985950b26005c28c851f186a12042eb80d1081a157c203800f05a20cda0e0cd6717ee06264848139844230ba096c017001201f2068c0170b1a03445cc8235181207046178221187a080c1258c350bae17444818237057e04f2068c0090259015e06d80d1007a2fdc1fa8a010e661cfc3538039080e30dc02b807b1869034606d88c4810b1ebc6198407186e0fd46b38bf7140218a43998c010f86119c6048c35010a0342054c7af1866359c5fb856b187a1cdc06d8b99040625040eb83f704a230da02bc4130f4a254c6008c091a060f82004c009186600fc06d813901521e34353800918660f0c61a87a500ae30dc2088464815330f40048c33007e036c01e8bf7015207dc09cc9f5180102a661e800918660f0c61a803d17ee0f1c06d85050152170a004c0db187a00f45fb85050716003c610820102720f1461a80090b861634142400982720f1461a80db187a1e343c886a703a6002461b8039000904e601e8bf7187a0e2c06d800f184204e43c986e3027a20ba09cc03d17ee30f41c580db001e30841008c390bfa117c054c58d086d014e6008053017630ca029c1fd0a42014c01781e1045202a43828c2f1bd6088460440a980a607f4290802f03c208a42828deb181230bc110818902721b7421683a6805f014c1018505005e1b9c66d86b503a61e340388391085a02a2168c2d3031a1ac2068c73f0d4e015420983df0749018e35280cf00c60342167c9f105a1048609082ce870716ac4f18cb682d305a41c343818176003a1b8c253018e15fc11f43658ca219621b1c50f07a5) (ReplayFast.packedGroup 6 0x35da073c07512ce263400b89a10d1e220c48681230e561e7439487b505f62b9c4d1853917be2674242899b01a315cc6bb407580ea073c03a80e71362245c4b381c301a2270400b89bf0a720de417c8c6100ea039c4d8891712ce070c06889c1002e26fc29c8c6901a201d418880e712ce26c41a483350696235c4da89c30286379c160810081a3036c068810d01f2039c07d8075136206ac11981150146035c0e7809f01de08dc308876307a626e2086c0d101f608cc068807501ce26c44b3810d1a1a270a086c34b000a0994062805e81f701d407389b106f2235c07d810d0172259a073c24101a301d44c280e7002e0342073c9d911da043449780b98692001203ac075036e02e45738a0c81730c24119407586f201d412080b908da26e44de86a3032d02e635182231a7634d412089170602005c4df85390d160c0c4d985df01ce0dbc12a85710ae626ec69f812d080a06940094075803a26dc506801714321a2c2fb837900ea09ec50b85dd026a24ec29c837f073e189c50a857306dd01d606181bb0bee0c4c09281ad032e11cc4f984d3009a1a5405c8cf500ea0ec40b1848d0052028426241bb88e6002a0dbca1b048227020d1c9590516255a0b9c35700aa1eea08dcae7002e034c47e886d11da23fc17f868d0342046c47c828b02e623ec2ee81190912068c39486c70ed61ed46bc845117be015401683570a721eea08dc01711fa15cc08d419788e6380a08dc427036e23dc58e811b120104e64ac887b055224ea03fc65906ca01fa07ec0fd0271025e07e8096831303f40c4406581fa01920cac0fd0675064e07e82b0822303f4088419181fa08c20c7c0fd031d03be07e80ee82f303f40ca411381fa044a0bbc0fd0459055e07e815682eb03f4223416781fa059a053c0fd014d05be07e830c829703f40f740bd81fa02f20a3c0fd05e9009607e8024827f03f42a9413181fa334208ec0fd0a55040607e847e81eb03f422640b981fa03d2054c0fd07cd01ee07e83ec80eb03f4670407381fa3692027c0fd0d05013607e8196803301f402780c7046a01b443288ab141a25144c682fb00e611ac0268bbd0032359c5cf401985f6088400c4073809e0134005405381fa16da027c06d094216540278865115626340cf8a0d00a6343451a4053868a1afc5328a2e809f013c43288ab141a25144c688ef05f60d0c00cc1cb14e205e400c404f88d60c8a026c595009a11ac268404d8b2a031c02685610aba156402780518c4e0ce2027c9630239013616c8a3510ca22ac506898d00da1a241a28ad102f22eca024ca5714ba286422a88fc807f03ec002403181fa05ba017c01b0159004e6b382b2800f09bc0e7813c800b001c00983f5000a2e5c1cc8c2300ae0642003c005172e001c01f801307ea0122003c013000a2e5c01e8bef1846014c01b80071825004e0028b970026103c26c4013800a2e5c02b8c2701b600e4616803d17de1414009840d184600dc1ca873319b61cfc0178031180a254c209807b184900c60028b9701b600f45f78c2d0f8637ac5fd82291a4607dc02689c6805f004c2068c2d000a2e5c01e8bef0a0a308c01b83950e6a1aa439e86e30e661cfc66d80570072014c6098201105e09bc0e882730a1a30342d2802f0f8637ac1438bfb045214640ef8218805f309c00a8c050172254c23e83f908261f4c36b8c2507620ebc0a3814a8027001426c8b96800b02ec002400787ea30b41fe83f71856309c2a680ed05ca002461485fb0b32222c13781cf03a10016611806b185a359c5f7800517f600bc3c78229000e304c03c8013070a01ca003cd6717de308c616800517f600bc3c782291bd63014035828f00a604fc48483f70416309c49986c104a100160358d67051e30b461185030f86001c0298031128200142038aa508ce01546124031921230146b38bef07ea0ff41fb8c2b184e15341d1825101da1b04499820b069a245411b82130c4d001e07e806b1ace0a3c5f780151826002c00383f507fa30ac158862b0011001e07e806b0016304c3e18c051ace0a3c5f78031185a140c551801507220f3c399873d0e6a00140e882730d4e1cfc35b86a9154a01d419d8c0d0f3e014402782f9026230ac2d28c250572117c296851d0a36163c0038c2705b602e2009c0a9049900165f7838b172e00145fd80731826014c09f4005972e2fbc500873d0dc614cc10180d30e6a1aa4399873f0a1604041c587c3180a004c22f84f70b8614646128069000a103c2038c2b184e0fec4a98c29082210941e983ba800b03f43e18c0504de005405681c702ea10444a98c270a9a094400284170d8216544c08237000e03b40bb417580d217dc13783bb001e304c17c838d08de22ca009cc0501a616340028c270856254a002c26f000a101c1288013098209f4360840a827f2e5c4fd81010e661cfc66d80bf0f1e18a41148a210856101c6f58c2712a63012029c13f00a6003a09fc13f001e036c611819302ea30b20c9c1931ace2fba0c9cc23001e036c5cb801b180a034c3148a0117f61ccc39f840f080e30ac61383fb12a630a4208842507a505d65cb801701a6064c2a6827d0ad205d4288824117de1204107419381fa005c260856b0d76140c5cb83910e661cfc00d8c05184e02e44a9847d0822017c0ba8655065e0fe422e819282eb005c2b5863d0a06)) (q (ReplayFast.packedGroup 6 0x12043ad40378072225c01b81af00ba002a01bc03706c60f441e98d3500722cf444b869f0b2610240c3811d018e14a42c98363002a002c02b843b06e201a41654057849207641894039850a00de00b80db043e0d4c1e9402f881a003a004c00901763052004cd67005e163400483f507ee15ac60c825104fa05fa004cc1f17da015c500873319b6002401b8c02801300245ca8deb0f8608a43c78bf8805f018c601838b00121f0c03c803907ea0fdc1fe802f0ad630642ab8c1c807300240318c030f862fe401c8c1e80c7359c5f680371ace015e5f68009172a015c3828203183d015e5f683f507ee0ff460c8c1d0a9a03b409e81e680732e5415580be801300f43dc816d0012300c05d8c15007a2fb40318705006f088460940098176305401e8bed037a006c2a7806318260f3c137813d04f21434605803901161f0c08f8bf91a120cc460f8bed006e14840318a0109ee0f3c3828a890e661ce42c686a70f02002460d83c5182e1e9402b40098bee09bc2fc800905fa0f6460e8c130c7a0d24259406387ee015e02b8c1880b70ccc20984410e85016616983bf0a520b3a02ac163013e0264150810080a32e6c65d404f990607dc652404d83f63132010c05900b605d200ec45306f5006600c83750482007416186970b4a06fc286864b00be0ffc027401d853e169454c80f3062205bc0474019853e0c5414f85a50b8a182434881bf003a0afc063801901860df411f862f19de085a00ec26901e600840bb4013865a004c0634019845200741ea400180020602009c1130625000e00a8003002600642df85590c96062200cc013002e005400c84e10ab60f8c0564019802a006400181951a7500660098017002a1a640018607015201340c4850d0ada06e400c807d0f7208f200cc0030d32181c05480bb0a1a15b402681b9002601e429683cd00f2005c00c404d8006181c014c5a101e9004e00180130d32182405486110a1a00542df83250179004e34c80030c221824054850d0ada103c268400381761a6400182a30052005c0078d671b6a0b84009811113b9004e00a801301d202740bd4003802e02b40018d0d04e9000e028801701fe000c0af823b015a2ae40b38dcc8007014400b81c70052164c0018309018e004c0208a9b09bd000e02a805109b2005c01485930d32018c063806503b2005418d800f038e02b46b3804d17fa000c02084de809b053c02640658cee005c0e380ad09ca09d408e861d17fa137c11f804102d5018e02a867700a2005c05680290b260dd4121810f1bd610e4032855d0007000c6a0405580a2005c0568593027e0f8a028c01701fe164c34c80548053164c34c8017005203fc02880558a7e052c26c807880a3005c01481c701fe164c34c80731ace003c26c805108c600ac1358121060e021c30e80c7009b07e44f1804c80a3164c34c8073002e0c2418280c704da014430e85e503b101461828309018e003c13a827100aa19dc2f3818f00a101560638157019e0ce2026c3551286218421489408053164c34c8073002e005420784070ac2156c151855f0372003c20f80f500fa01341848305018e055c0658055014a0274014826301ee01ba02ac305061201cc05784a505d20d1c0368bd6809b005c2c986990546156c00a855f0bb2107c07a8073037215846da82e1015e118c0158cfb0a5e0c1c0bc80c7019e0c7a024c01704a2101c4f780ac808708a4016c049128a01d4024887b0342005c4ae868f122e0d641b48ae712be04d46c487290e4a1cac363876b0f6a1e740168bdf01a2068a016cae7026a257c43d801712ba200c40380d30a6214d4021895902721054264811915f637fc2ee85991af204cc02a80e3005a01c40b986af0ae61d7427186d90c4a10f2021c0db15ce06b406184730376042c1e9831300860494026404981ce01d400e806300921a3c1b48ae7026a020c10f8d0d0896075c239811b09420d0c6b581b30e5204ec3da8a59117611845274083802e15ac1b48ae7026a026c051811b068e06746b5872d0da202442358473010622e421888be810711cc2358d6b0e4e1bcc39486c7033a020c5298a5f1af211541138a59040624144b58573149102460d680a10216002c250862102b2035c09b804c810711ac24a866702e1012603180e7002e01d41b4801d117a26fc0d082fb15ce029c52d87290ed603bc0418a3d0146012425a8d19021619bc235847314a237fc21a80910806125a041c01701de29741a288bd05f6068405387270de61cb436887290e1e030c0d68ae714b608145e9822514ae27ac104808311fa299404c809f028a12e40a6866f0ce6013424d8473047e0a840788131024d020e1a281a10952056417b8083026e282430f832b04aa097c17689f681df005c5738a5b0d1a0da46c68d0d03ae28f408d841d14ad018e073807506d20074063806305f622aa031c06302a203bc0d088aa81df005c6c4872b0f3a22ac0778a270ae60b7c0b28d7681df362439386f30e521b1c1b48a2d144e15cc0778d7901f236340518347044e080c4b540f9884e2882077c46b07d233f2053c36b05120d0c52e8d0d11f9018e00b8a310c4e029c00d8062814f189c06183b501de06840ce80a710d903be00b82df02ca28cc07781ad08d6087c2698a3509420d14171817081df1a3c1b9872b0f3a1ca43da85e10cce) (q (ReplayFast.packedGroup 6 0xc203800d001201e434f8d45008a02c43e18020801b000469e400b82b61a7c0038a650056001c21080170671001e00380110002002400983c100f20034005827500d2069a008c00700120044009c0130092119a009c001017601e2008c001000e0f0403c82810092004a006c007002a00042ae85610d26156402b800d0afa003c03c806912c6014a007c009000d0036003856100ae0004006800900f10036003855d0b0a258c07a400b8b2a164c05d855f000200d4005852d00d2175c030818d00b2101c06a400b817600d40008079078a00da003c323167900160058001800e00140008027000e34340074007800a000412980051b7615aa002c01b0d3e001400a8d3b1a6a164c00385590aba193403d801f0681001e00d82431bd60014000801b00fa359c003800d1a6a34ec28a8011048600540c9846b003225141aa8049008d006603e82d905ba2424440886312ca0d5400c897706060c1c4b78991083609fa00cc0b5033e045c6e44011800e0014510400d8d3e006c0d78243004600340548011011e001c00c8d0d14ca10e4127801c80470afc0d4401b80361a7c000832709a1006e003869f000a000400c8d0d1ace09d46e68a650036000c0b480290092071c07f8313024a004c04083bb0be611a200ec63b01e9006e1ee80288033001c007c0010159001e2078d99030e061469d855f0ab6158434f8001002a164c003837117fa00642c38d17001d006669d80030625003e2c381790bd5001e2c98b3d0abe158434f80070c22051a003cdb501d234ec6b38db5000a000400180af0626174400789dc800b0e04000c00700020012009cce7018d003e11b85950b2601cc12c40078026103c0be80db002e001c01180c10026003c28783cd0036006420380a115fe0ec424e40198026003c28785110031006e2078012801f003c0058017000e008c0608bad0ace153400d801d1ace009200ec0db079a00bc00e8afe805f12d400940258026006c00cc007001e006406d8017014600b41148089007d006e2068013802e15ac003c00f000e112a007c02f004a004c02580db003600c46b3801709820054036800f17220f4c35d82411a4e2e3401c8d3f01ca00642b8846b05b200ec01e8033119202e4486403d86aa076c055841b048e0fdc0da403b924627ac4f3835d13d900e60eb82508037004c203802f004a012c4088d3e802700bc225802f0072006c012803b061602cc07280170ca6004a01dc105005d00e600c831280633434017c0170ad6028c06d8d67006200f405d83cd005e010c01c402f802e15ac01280bb0136101c6b3803d005e02840188023003600b411480c701ae037402f803b1a7e03340e4403f92be2574464896110f6256c486868b0332057201ec017161900ee0a98cc518ce32fc14b84e68063128469d8004804b009432a844a804b143400b801500622eb406080250b9900c600b8030806b0f2400483cc80670d44019402b8b260322014c01700060e0423d4021979a32cc64d8cb500b632c2008c18b012d003e00b80848013010400480db007601dc0108dcd1ab50026007804d01b600a401e804100d601742ca83c5018e13740048479056a257c177813d1242217c48d80b70d1a2a0421488c31a8a253a004c041005200f4007804d0b2a164c06d8015078e05241e2805d002209143dc803f09b2002403f855b0abe0a4c01a8393026a1ccc3808051043a019418b82b50b0e0974015804e80a3003c020859301b6091408180c6809f013c62a404d8576010619f800f9a7a003c1e38054807f014401f8201009900260048041040207ec5f4404197ea07cc5ff402981b20ab400780db08f200a469e836d008100a610880290cd5003e02e805501b6003a02ac00100f900a62cf80288083343406d80ac807f192463d401988f200da002c043018d00066b3898d0002090402f80c50399000606d824100be0314000800506ee00fc00c81b10f5e08840da804100ce0fdc0468a208083005c128840718fe15aa00cc05f0082006469f4041807e0a0c02088c700c60d3c072894c808319e400b80a31bde15ac49980e5066a247201fc24100be0314000800506aa251200cc01704a2101c0eb856a800b120429384228003017c0628241002e0c0c18380db000a000417980190306018c1a4803f054d006600a80170146026402a819b028a15ac152825b1a7d001618180150356010407e810880031ebc00080df057e00140378bf5052a31ec00c85ce800b034c5ec8cc106aa31a4648850b061d000600b82d913da26bc448881d13c224742ba868b0b221e6c3d087970dd21ed46948bdf13be04940808137000207140388bd906aa0014650812f057e0834105847509b632ac2ed80e080030d7c5d48c5317ea081c094812b04560002038c221178a07d4117406f84420a446034063923a041c3d180048097017c3de402f809600bc03140658b2a164c1f084330439018e025835b001d012e00b81910ad5001e00580070f7a1954573804b0a2203ac177404b897a036c6868015051a13bc27a854d03ca024c0a04007897a002c6868655015a012c0ee865b000e036c3de8b910176019435d817f04a202541e680e51a7e069a025c5151a7a018c32a817f009501b606d81610752343a032c0171a1a0e1a031c98d11de288450683430a81015e1e08d7c8073) (ReplayFast.packedGroup 1 0x469e800304a600040aa802c8007003c00180070281000e00280070002002c1fa85610176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20630 : (runProg 6 (evenMask 217) (s20630,get4 s20630 0) p20630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4186,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5662,Z985,Z985⟩,⟨(R u118 Z1956 118),Z7067,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3095⟩,⟨⟨Z194,(R (R (R Z4942 u36 36) u76 76) u86 86),Z194,Z194⟩,⟨Z1297,Z5994,Z1297,Z1297⟩,⟨Z2303,(R Z7304 u116 116),Z2303,Z2303⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z5177 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1414,Z6290,Z1414,Z1414⟩,(R u49 Z2543 49),Z3553⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6670,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2846 127),Z3746⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R (R (R Z5754 u36 36) u42 42) u106 106),Z1081,Z1081⟩,⟨(R (R Z2027 u104 104) u111 111),Z7117,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u70 Z286 70),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1322,Z6122,Z1322,Z1322⟩,⟨Z2348,(R (R Z7441 u94 94) u116 116),Z2348,Z2348⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z555 79),(R Z5227 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,Z6402,Z1492,Z1492⟩,(R u49 Z2598 49),Z3603⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z6753 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2943 113),Z3831⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4578 u36 36),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1216 88),(R (R Z5801 u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2121,Z7176,Z2121,Z2121⟩,(R Z3198 u54 54)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,Z6186,Z1370,Z1370⟩,⟨(R u112 Z2390 112),(R (R Z7694 u94 94) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417⟩,⟨⟨(R u79 Z646 79),(R (R Z5268 u36 36) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R Z6503 u94 94),Z1513,Z1513⟩,(R Z2672 u36 36),Z3644⟩,⟨⟨Z864,(R (R Z5492 u42 42) u106 106),Z864,Z864⟩,⟨Z1846,Z6783,Z1846,Z1846⟩,Z2995,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4774 u36 36) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1265,Z5855,Z1265,Z1265⟩,⟨(R Z2236 u111 111),(R Z7235 u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5120 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,Z6230,Z1398,Z1398⟩,(R u49 Z2518 49),Z3495⟩,⟨⟨Z704,(R (R (R Z5297 u42 42) u84 84) u106 106),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6567,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u118 Z2793 118),Z3701⟩,⟨⟨Z940,(R Z5548 u36 36),Z940,Z940⟩,⟨Z1896,(R Z6860 u116 116),Z1896,Z1896⟩,(R u63 Z3037 63),(R (R Z4022 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4250 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5690 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u118 Z1967 118),Z7081,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3101⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1301,Z6014,Z1301,Z1301⟩,⟨Z2326,Z7333,Z2326,Z2326⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1433,Z6310,Z1433,Z1433⟩,(R u49 Z2550 49),Z3563⟩,⟨⟨(R u79 Z745 79),(R (R Z5373 u36 36) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6687,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2852 127),Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4514 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5762 u36 36),Z1129,Z1129⟩,⟨(R u40 Z2034 40),(R Z7122 u94 94),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u70 Z295 70),(R Z5010 u76 76),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1329,Z6131,Z1329,Z1329⟩,⟨Z2368,(R Z7584 u94 94),Z2368,Z2368⟩,Z3320⟩,⟨⟨Z567,(R (R Z5237 u36 36) u84 84),Z567,Z567⟩,⟨(R Z1497 u94 94),Z6419,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2634 113),Z3616⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5417 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1796,(R Z6761 u116 116),Z1796,Z1796⟩,(R u113 Z2953 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4622 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5821 u42 42) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2135,Z7184,Z2135,Z2135⟩,(R Z3203 u54 54)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1377,Z6198,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7729 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R (R Z5274 u36 36) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,Z6534,Z1517,Z1517⟩,(R u118 (R u113 Z2727 113) 118),Z3661⟩,⟨⟨Z887,(R Z5511 u36 36),Z887,Z887⟩,⟨(R (R Z1865 u104 104) u116 116),Z6812,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3006,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4883 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,Z5923,Z1285,Z1285⟩,⟨(R Z2241 u111 111),(R (R Z7245 u94 94) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z437 65),Z5137,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,Z6246,Z1402,Z1402⟩,(R u113 Z2527 113),Z3510⟩,⟨⟨(R u70 Z715 70),(R Z5327 u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1606,(R Z6591 u116 116),Z1606,Z1606⟩,(R u118 (R Z2802 u86 86) 118),Z3716⟩,⟨⟨(R Z964 u84 84),(R (R Z5567 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1906,Z7037,Z1906,Z1906⟩,(R u127 Z3051 127),(R (R (R Z4094 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4276 u36 36) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R Z5716 u36 36),Z1038,Z1038⟩,⟨Z1977,Z7106,Z1977,Z1977⟩,Z3113⟩,⟨⟨(R u65 Z233 65),(R (R Z4969 u36 36) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1305,Z6026,Z1305,Z1305⟩,⟨Z2330,(R (R Z7350 u94 94) u116 116),Z2330,Z2330⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5207 u84 84) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6319,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u118 (R u113 Z2574 113) 118),Z3577⟩,⟨⟨(R u79 Z751 79),(R (R Z5380 u36 36) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1735 u36 36),(R Z6706 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2881 u24 24) u54 54),Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4528 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5771 u36 36) u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z7134 u116 116),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R (R Z5022 u42 42) u76 76) u106 106),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R Z1336 u94 94),(R Z6158 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2372 u48 48),(R Z7634 u94 94),(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3352⟩,⟨⟨Z582,(R Z5247 u84 84),Z582,Z582⟩,⟨Z1503,Z6455,Z1503,Z1503⟩,Z2652,Z3620⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5424 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,(R Z6768 u94 94),Z1800,Z1800⟩,Z2965,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4656 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5840 u42 42) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2214,Z7192,Z2214,Z2214⟩,Z3215⟩,⟨⟨Z349,(R (R Z5078 u36 36) u86 86),Z349,Z349⟩,⟨Z1389,Z6210,Z1389,Z1389⟩,(R u112 (R (R Z2501 u104 104) u111 111) 112),Z3456⟩,⟨⟨Z669,(R Z5282 u84 84),Z669,Z669⟩,⟨Z1521,Z6546,Z1521,Z1521⟩,(R u113 Z2739 113),Z3670⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5522 u36 36),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6829 u94 94),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z3014 u106 106),Z3881⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4923 u76 76) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1289,Z5962,Z1289,Z1289⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z7256,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),(R Z5154 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z6259,Z1406,Z1406⟩,(R u113 Z2531 113),Z3527⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5333 u42 42) u86 86) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1630 u24 24),Z6615,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2806,Z3726⟩,⟨⟨Z969,(R Z5598 u36 36),Z969,Z969⟩,⟨Z1920,Z7043,Z1920,Z1920⟩,(R u127 Z3062 127),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4344 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),(R (R Z5735 u42 42) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,Z7110,Z2016,Z2016⟩,(R Z3121 u116 116)⟩,⟨⟨(R u70 Z275 70),(R Z4980 u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1310,Z6106,Z1310,Z1310⟩,⟨(R Z2343 u111 111),(R Z7396 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z519 15),(R Z5223 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z6335,Z1452,Z1452⟩,Z2594,Z3593⟩,⟨⟨(R u15 Z759 15),(R Z5384 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1760 u106 106),Z6747,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2920 49),Z3827⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4558 u36 36),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 Z1159 88),(R (R Z5789 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),Z7166,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1363,Z6170,Z1363,Z1363⟩,⟨(R u112 Z2378 112),(R Z7649 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩,⟨⟨(R u15 Z621 15),(R Z5259 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,(R Z6494 u94 94),Z1509,Z1509⟩,Z2665,Z3637⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5466 u36 36) u42 42) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1813,(R Z6776 u116 116),Z1813,Z1813⟩,(R Z2989 u42 42),Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4674,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1248,(R (R Z5845 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2224,(R Z7224 u116 116),Z2224,Z2224⟩,(R u63 Z3232 63)⟩,⟨⟨(R u70 Z390 70),Z5103,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1394,Z6218,Z1394,Z1394⟩,(R u49 Z2509 49),Z3465⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6555,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u118 Z2781 118),Z3694⟩,⟨⟨Z922,(R (R Z5535 u42 42) u106 106),Z922,Z922⟩,⟨Z1874,(R (R Z6836 u94 94) u116 116),Z1874,Z1874⟩,Z3018,Z4006⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4928 u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1293,Z5982,Z1293,Z1293⟩,⟨(R u112 Z2285 112),(R Z7287 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u127 Z3254 127)⟩,⟨⟨Z459,(R (R Z5165 u42 42) u106 106),Z459,Z459⟩,⟨Z1410,Z6275,Z1410,Z1410⟩,(R u113 Z2536 113),Z3536⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1655 u94 94),Z6627,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z2834 127),Z3732⟩,⟨⟨Z978,(R (R Z5636 u42 42) u106 106),Z978,Z978⟩,⟨(R u40 Z1926 40),Z7056,(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z3085,(R (R Z4164 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4225 u42 42) u84 84) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R (R (R Z5665 u36 36) u42 42) u106 106),Z986,Z986⟩,⟨(R u70 Z1957 70),Z7070,(R u70 Z1957 70),(R u70 Z1957 70)⟩,Z3096⟩,⟨⟨(R u1 Z207 1),(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1298,Z5998,Z1298,Z1298⟩,⟨Z2304,Z7320,Z2304,Z2304⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z5194 u84 84) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1421,Z6298,Z1421,Z1421⟩,(R u49 Z2544 49),Z3557⟩,⟨⟨(R u79 Z742 79),(R (R Z5363 u36 36) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6671,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2847 127),Z3747⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4488 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5755 u36 36),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7118 u94 94),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u70 Z288 70),(R (R Z5002 u36 36) u76 76),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1323,(R Z6125 u94 94),Z1323,Z1323⟩,⟨Z2356,(R Z7567 u94 94),Z2356,Z2356⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R Z6406 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u49 Z2610 49),Z3613⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z6754,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2946 113),Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4586 u36 36),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1217 88),(R (R Z5817 u42 42) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2130 u106 106),(R Z7177 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3200⟩,⟨⟨(R u79 Z334 79),(R Z5059 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z6190 u94 94),Z1371,Z1371⟩,⟨Z2394,(R Z7696 u94 94),Z2394,Z2394⟩,Z3418⟩,⟨⟨(R u79 Z647 79),(R (R Z5269 u36 36) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R Z6511 u94 94),Z1514,Z1514⟩,(R Z2673 u36 36),Z3645⟩,⟨⟨Z875,(R (R Z5493 u42 42) u106 106),Z875,Z875⟩,⟨Z1848,Z6785,Z1848,Z1848⟩,Z2998,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4789 u36 36) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1267,Z5887,Z1267,Z1267⟩,⟨(R Z2237 u111 111),Z7237,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z415 1),Z5127,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z6231,Z1399,Z1399⟩,(R u49 Z2524 49),Z3496⟩,⟨⟨(R u70 Z706 70),(R Z5315 u86 86),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6571,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u118 Z2796 118),Z3703⟩,⟨⟨Z941,(R Z5550 u36 36),Z941,Z941⟩,⟨Z1897,Z6873,Z1897,Z1897⟩,(R u127 Z3045 127),(R (R Z4024 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4267 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R (R Z5692 u42 42) u106 106),Z1025,Z1025⟩,⟨(R u70 Z1968 70),Z7095,(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z3107⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4966 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1302,Z6015,Z1302,Z1302⟩,⟨Z2327,(R Z7340 u116 116),Z2327,Z2327⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5199 u84 84) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6311,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u49 Z2551 49),Z3572⟩,⟨⟨(R u79 Z747 79),(R (R Z5374 u36 36) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z6691 u116 116),Z1712,Z1712⟩,Z2855,Z3774⟩⟩,⟨⟨⟨Z35,(R Z4516 u36 36),Z35,Z35⟩,⟨Z1141,(R Z5763 u36 36),Z1141,Z1141⟩,⟨(R u40 Z2040 40),(R Z7124 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R (R (R Z5014 u36 36) u42 42) u76 76) u106 106),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1330,Z6139,Z1330,Z1330⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z7585 u94 94) u116 116),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3324⟩,⟨⟨Z576,(R (R (R Z5240 u42 42) u84 84) u106 106),Z576,Z576⟩,⟨Z1499,(R Z6438 u116 116),Z1499,Z1499⟩,(R u113 Z2635 113),Z3617⟩,⟨⟨(R u79 Z792 79),Z5418,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1797,Z6763,Z1797,Z1797⟩,(R u113 Z2955 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4624 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5822 u42 42) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2189,(R Z7185 u116 116),Z2189,Z2189⟩,(R u118 Z3208 118)⟩,⟨⟨(R u79 Z343 79),(R Z5072 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z6199,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7731 u94 94) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R (R Z5275 u36 36) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1518,Z6535,Z1518,Z1518⟩,(R u118 (R u113 Z2731 113) 118),Z3663⟩,⟨⟨Z888,(R (R Z5514 u42 42) u106 106),Z888,Z888⟩,⟨(R Z1866 u104 104),Z6817,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3009,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4905 u76 76) u86 86),Z141,Z141⟩,⟨Z1286,(R Z5943 u116 116),Z1286,Z1286⟩,⟨Z2242,(R Z7247 u94 94),Z2242,Z2242⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z440 65),(R Z5138 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R Z6250 u94 94),Z1403,Z1403⟩,(R u113 Z2528 113),Z3512⟩,⟨⟨(R Z720 u94 94),(R Z5328 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1627 u24 24),Z6599,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u118 (R Z2803 u86 86) 118),Z3719⟩,⟨⟨(R Z965 u84 84),(R (R Z5569 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,Z7040,Z1911,Z1911⟩,(R u127 Z3056 127),(R (R (R Z4096 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4286 u42 42) u86 86) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,Z5723,Z1048,Z1048⟩,⟨(R u40 Z1978 40),(R Z7107 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3116⟩,⟨⟨(R u65 Z237 65),(R Z4970 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1306,Z6027,Z1306,Z1306⟩,⟨Z2331,(R Z7352 u94 94),Z2331,Z2331⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5208 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6327,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u113 Z2575 113),Z3578⟩,⟨⟨(R u79 Z752 79),(R (R Z5381 u36 36) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6707 u116 116),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u118 (R u88 Z2889 88) 118),Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4534,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5772 u36 36) u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z7136,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,(R u127 Z3163 127)⟩,⟨⟨Z300,(R Z5026 u76 76),Z300,Z300⟩,⟨(R Z1339 u94 94),(R Z6159 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z7635 u94 94),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3355⟩,⟨⟨Z588,(R (R Z5248 u36 36) u84 84),Z588,Z588⟩,⟨Z1504,Z6458,Z1504,Z1504⟩,Z2656,Z3632⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5436 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z6769,Z1808,Z1808⟩,Z2976,Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4664 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5841 u42 42) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2217,(R Z7199 u116 116),Z2217,Z2217⟩,(R u118 Z3217 118)⟩,⟨⟨Z353,(R (R (R Z5081 u42 42) u86 86) u106 106),Z353,Z353⟩,⟨Z1390,Z6211,Z1390,Z1390⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),Z3458⟩,⟨⟨Z671,(R Z5283 u84 84),Z671,Z671⟩,⟨Z1522,Z6547,Z1522,Z1522⟩,(R u113 Z2743 113),Z3686⟩,⟨⟨(R Z914 u84 84),(R (R Z5525 u42 42) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6831 u94 94),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z3015 u106 106),Z3885⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4924 u76 76) u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1290,Z5963,Z1290,Z1290⟩,⟨(R u112 Z2273 112),(R Z7269 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),(R Z5155 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,Z6262,Z1407,Z1407⟩,(R u113 Z2533 113),Z3528⟩,⟨⟨(R u15 Z731 15),(R Z5334 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1631 u24 24),(R Z6618 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2814 63),Z3727⟩,⟨⟨Z972,(R (R Z5601 u42 42) u106 106),Z972,Z972⟩,⟨Z1922,Z7045,Z1922,Z1922⟩,(R u127 Z3063 127),(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),(R (R Z5736 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,Z7113,Z2019,Z2019⟩,(R Z3122 u116 116)⟩,⟨⟨(R u70 Z277 70),(R (R Z4981 u36 36) u76 76),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1316,Z6110,Z1316,Z1316⟩,⟨(R Z2344 u111 111),(R Z7423 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u15 Z531 15),(R Z5224 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z6338 u116 116),Z1471,Z1471⟩,(R u49 Z2595 49),Z3594⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u106 106),Z6748,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2921 49),Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4562 u36 36) u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),(R (R Z5796 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),Z7169,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3175⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1364,Z6174,Z1364,Z1364⟩,⟨Z2384,(R Z7686 u116 116),Z2384,Z2384⟩,Z3395⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z6495 u94 94),Z1510,Z1510⟩,(R Z2668 u36 36),Z3639⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5481 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,Z6778,Z1814,Z1814⟩,(R Z2990 u42 42),Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4676,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,(R (R Z5850 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2225,Z7226,Z2225,Z2225⟩,(R u63 Z3233 63)⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z5104,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1395,Z6219,Z1395,Z1395⟩,(R u49 Z2511 49),Z3488⟩,⟨⟨(R Z696 u6 6),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u118 Z2782 118),Z3696⟩,⟨⟨Z934,Z5540,Z934,Z934⟩,⟨Z1892,(R Z6838 u94 94),Z1892,Z1892⟩,(R u63 Z3023 63),(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1294,(R Z5986 u94 94),Z1294,Z1294⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7291 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨Z471,(R (R Z5172 u42 42) u106 106),Z471,Z471⟩,⟨Z1411,Z6278,Z1411,Z1411⟩,(R u113 Z2538 113),Z3538⟩,⟨⟨(R u15 Z737 15),(R Z5346 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2837 127),Z3733⟩,⟨⟨Z979,(R (R Z5637 u42 42) u106 106),Z979,Z979⟩,⟨Z1929,(R Z7057 u94 94),Z1929,Z1929⟩,Z3086,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z5671 u36 36),Z990,Z990⟩,⟨(R u70 Z1959 70),(R Z7071 u94 94),(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z3097⟩,⟨⟨(R u1 Z213 1),(R (R Z4950 u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1299,Z5999,Z1299,Z1299⟩,⟨Z2314,(R Z7321 u94 94),Z2314,Z2314⟩,(R u63 Z3265 63)⟩,⟨⟨Z491,(R (R Z5196 u84 84) u86 86),Z491,Z491⟩,⟨Z1424,Z6302,Z1424,Z1424⟩,(R u49 Z2545 49),Z3560⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5366 u42 42) u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6675,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2849 127),Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u54 54),(R Z5756 u36 36),(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R (R Z1100 u6 6) u24 24) u54 54)⟩,⟨(R Z2029 u111 111),(R Z7119 u94 94),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u70 Z291 70),(R Z5003 u76 76),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1324,(R Z6126 u94 94),Z1324,Z1324⟩,⟨Z2357,(R Z7575 u116 116),Z2357,Z2357⟩,Z3317⟩,⟨⟨(R u79 Z557 79),(R Z5234 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z6410,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2632 113),Z3614⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),Z6756,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2947 113),Z3842⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4594 u42 42) u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 Z1218 88),(R (R Z5818 u42 42) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),Z7178,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3201 u54 54)⟩,⟨⟨(R u79 Z335 79),(R Z5062 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z6194,Z1375,Z1375⟩,⟨(R Z2399 u106 106),(R Z7708 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3420⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5270 u36 36) u42 42) u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R (R Z6522 u94 94) u116 116),Z1515,Z1515⟩,Z2700,Z3647⟩,⟨⟨Z877,Z5509,Z877,Z877⟩,⟨Z1853,(R Z6790 u116 116),Z1853,Z1853⟩,Z3002,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4861 u36 36) u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,Z5891,Z1282,Z1282⟩,⟨(R Z2238 u111 111),(R Z7238 u94 94),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z426 1),(R Z5128 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z6234,Z1400,Z1400⟩,(R u113 Z2525 113),Z3498⟩,⟨⟨Z710,(R (R Z5317 u36 36) u86 86),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6587,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u118 Z2800 118),Z3704⟩,⟨⟨Z961,(R (R Z5552 u42 42) u106 106),Z961,Z961⟩,⟨Z1899,(R Z6878 u116 116),Z1899,Z1899⟩,(R u127 Z3049 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4270 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,(R (R (R Z5710 u36 36) u42 42) u106 106),Z1027,Z1027⟩,⟨(R u118 (R u70 Z1969 70) 118),(R Z7096 u94 94),(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,Z3109⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4967 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1303,(R Z6018 u116 116),Z1303,Z1303⟩,⟨Z2328,Z7342,Z2328,Z2328⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),Z6314,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u118 (R u113 Z2572 113) 118),Z3574⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5375 u36 36) u42 42) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6698,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,Z2859,Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4522,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5768 u36 36) u42 42) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2046 40),(R (R Z7125 u94 94) u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z5018 u36 36) u76 76),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1334,Z6147,Z1334,Z1334⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7587 u94 94),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3325⟩,⟨⟨Z579,(R Z5241 u84 84),Z579,Z579⟩,⟨Z1501,(R Z6450 u94 94),Z1501,Z1501⟩,(R u113 Z2636 113),Z3618⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5419,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1798,Z6764,Z1798,Z1798⟩,(R u113 Z2956 113),Z3849⟩⟩,⟨⟨⟨Z88,(R (R Z4650 u42 42) u106 106),Z88,Z88⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5823,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2191,Z7187,Z2191,Z2191⟩,(R u118 Z3211 118)⟩,⟨⟨(R u79 Z344 79),(R Z5074 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,Z6202,Z1383,Z1383⟩,⟨(R u112 Z2492 112),(R Z7767 u116 116),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3454⟩,⟨⟨(R u79 Z659 79),(R (R Z5276 u36 36) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,Z6538,Z1519,Z1519⟩,(R u118 (R u113 Z2732 113) 118),Z3665⟩,⟨⟨Z889,Z5519,Z889,Z889⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6818 u94 94),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3012 u106 106),Z3879⟩⟩,⟨⟨⟨Z158,(R (R (R Z4914 u42 42) u76 76) u106 106),Z158,Z158⟩,⟨Z1287,Z5951,Z1287,Z1287⟩,⟨Z2252,Z7251,Z2252,Z2252⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5141 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z6254,Z1404,Z1404⟩,(R u113 Z2529 113),Z3521⟩,⟨⟨(R u15 Z726 15),(R Z5329 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),Z6607,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u118 (R Z2804 u86 86) 118),Z3722⟩,⟨⟨(R Z966 u84 84),(R (R Z5570 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,Z7041,Z1912,Z1912⟩,(R u127 Z3057 127),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4288 u42 42) u86 86) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z5725 u42 42) u106 106),Z1063,Z1063⟩,⟨Z2003,Z7108,Z2003,Z2003⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,Z6102,Z1307,Z1307⟩,⟨Z2338,(R Z7359 u116 116),Z2338,Z2338⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z512,(R (R Z5212 u36 36) u84 84),Z512,Z512⟩,⟨(R (R Z1446 u76 76) u84 84),Z6331,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u113 Z2576 113),Z3589⟩,⟨⟨(R u79 Z754 79),(R Z5382 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u42 42),Z6736,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u118 (R u88 Z2900 88) 118),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4542,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z5773 u36 36) u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z7144,Z2083,Z2083⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z308 15),(R Z5027 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1340 u94 94),Z6166,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2376 112),(R (R Z7640 u94 94) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3357⟩,⟨⟨Z590,(R (R (R Z5251 u42 42) u84 84) u106 106),Z590,Z590⟩,⟨Z1505,(R Z6482 u116 116),Z1505,Z1505⟩,Z2658,Z3633⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5447 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z6771,Z1809,Z1809⟩,Z2978,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4668 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z5842 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2218,Z7215,Z2218,Z2218⟩,(R u118 Z3220 118)⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z5082 u86 86),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1392,Z6214,Z1392,Z1392⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3460⟩,⟨⟨Z690,(R Z5284 u84 84),Z690,Z690⟩,⟨Z1523,Z6551,Z1523,Z1523⟩,(R u113 Z2744 113),Z3690⟩,⟨⟨(R Z915 u86 86),(R Z5532 u36 36),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,(R Z6833 u94 94),Z1871,Z1871⟩,(R Z3016 u106 106),Z3886⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4926 u76 76) u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1291,Z5970,Z1291,Z1291⟩,⟨(R u112 Z2274 112),Z7271,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z450 65),(R Z5156 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1408,Z6270,Z1408,Z1408⟩,(R u113 Z2534 113),Z3531⟩,⟨⟨(R u15 Z732 15),(R Z5340 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1649 88),(R Z6619 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u63 Z2815 63),Z3729⟩,⟨⟨Z973,Z5606,Z973,Z973⟩,⟨Z1924,(R Z7050 u116 116),Z1924,Z1924⟩,Z3068,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4383 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),(R (R Z5737 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7114,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u70 Z282 70),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1317,Z6111,Z1317,Z1317⟩,⟨(R Z2345 u111 111),(R Z7434 u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5225 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z6346,Z1490,Z1490⟩,(R u49 Z2596 49),Z3595⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1763 u106 106),Z6749,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2932 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4564 u36 36) u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1162 88),(R (R Z5799 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R Z7171 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3177⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z6175,Z1366,Z1366⟩,⟨(R u112 Z2388 112),(R Z7689 u94 94),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3397⟩,⟨⟨(R u15 Z634 15),(R Z5266 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1511,(R Z6498 u94 94),Z1511,Z1511⟩,(R Z2670 u36 36),Z3641⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5488 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,Z6781,Z1815,Z1815⟩,(R Z2991 u42 42),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,(R (R Z5851 u42 42) u106 106),Z1260,Z1260⟩,⟨Z2229,(R Z7227 u94 94),Z2229,Z2229⟩,(R u63 Z3234 63)⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5108 u42 42) u106 106),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1396,(R Z6222 u116 116),Z1396,Z1396⟩,(R u49 Z2514 49),Z3489⟩,⟨⟨(R Z697 u6 6),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 Z2790 118),Z3697⟩,⟨⟨Z935,(R (R (R Z5544 u36 36) u42 42) u106 106),Z935,Z935⟩,⟨Z1893,(R Z6845 u116 116),Z1893,Z1893⟩,(R u63 Z3024 63),Z4016⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4935 u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1295,Z5990,Z1295,Z1295⟩,⟨Z2295,(R Z7296 u94 94),Z2295,Z2295⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z5175 u42 42) u106 106),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1412,Z6279,Z1412,Z1412⟩,(R u113 Z2540 113),Z3539⟩,⟨⟨(R u15 Z738 15),(R Z5352 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6662 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2840 127),Z3739⟩,⟨⟨Z980,(R Z5653 u36 36),Z980,Z980⟩,⟨(R u40 Z1935 40),Z7058,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3091,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4227 u42 42) u84 84) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z992 u24 24),(R (R Z5687 u42 42) u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u118 (R u70 Z1960 70) 118),(R Z7079 u116 116),(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,Z3100⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4951 u76 76) u86 86),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1300,Z6007,Z1300,Z1300⟩,⟨Z2319,(R Z7332 u94 94),Z2319,Z2319⟩,(R u63 Z3266 63)⟩,⟨⟨Z502,(R (R Z5197 u84 84) u86 86),Z502,Z502⟩,⟨Z1427,(R Z6306 u94 94),Z1427,Z1427⟩,(R u49 Z2549 49),Z3561⟩,⟨⟨(R u79 Z744 79),(R Z5371 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6678 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2850 127),Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u54 54),(R (R (R Z5761 u36 36) u42 42) u106 106),(R (R (R Z1102 u6 6) u24 24) u54 54),(R (R (R Z1102 u6 6) u24 24) u54 54)⟩,⟨(R u40 Z2033 40),(R Z7120 u94 94),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R (R Z5005 u42 42) u76 76) u106 106),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1328,Z6130,Z1328,Z1328⟩,⟨Z2358,Z7577,Z2358,Z2358⟩,Z3318⟩,⟨⟨(R Z562 u76 76),(R Z5236 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u94 94),Z6411,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2633 113),Z3615⟩,⟨⟨(R u79 Z787 79),(R Z5407 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),Z6760,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2952 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4596 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1228 88),(R (R Z5820 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),Z7180,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3202 u54 54)⟩,⟨⟨(R u79 Z340 79),(R (R Z5063 u36 36) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,Z6195,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7711 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434⟩,⟨⟨(R u79 Z656 79),(R (R Z5272 u36 36) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z6531 u94 94),Z1516,Z1516⟩,(R u49 Z2719 49),Z3651⟩,⟨⟨Z886,Z5510,Z886,Z886⟩,⟨Z1859,(R Z6807 u94 94),Z1859,Z1859⟩,Z3004,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4876 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,Z5915,Z1283,Z1283⟩,⟨(R Z2240 u111 111),(R Z7244 u94 94),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5131 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z6242,Z1401,Z1401⟩,(R u113 Z2526 113),Z3505⟩,⟨⟨(R u70 Z712 70),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u118 (R Z2801 u86 86) 118),Z3706⟩,⟨⟨Z962,(R (R Z5566 u42 42) u106 106),Z962,Z962⟩,⟨Z1905,(R Z6882 u116 116),Z1905,Z1905⟩,(R u127 Z3050 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4274 u36 36) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5715 u36 36),Z1032,Z1032⟩,⟨(R u118 (R u70 Z1970 70) 118),(R Z7104 u116 116),(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,Z3110⟩,⟨⟨(R u65 Z232 65),(R Z4968 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R Z6019 u116 116),Z1304,Z1304⟩,⟨Z2329,(R Z7343 u94 94),Z2329,Z2329⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5202 u84 84) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),Z6315,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u118 (R u113 Z2573 113) 118),Z3575⟩,⟨⟨(R u79 Z749 79),(R (R Z5376 u36 36) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6699,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u40 Z2876 40),Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4527 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z5769 u36 36) u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z7127 u94 94),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z5019 u36 36) u76 76),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R Z1335 u94 94),Z6155,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z7633 u94 94),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,Z3351⟩,⟨⟨Z580,(R Z5245 u84 84),Z580,Z580⟩,⟨Z1502,Z6454,Z1502,Z1502⟩,(R Z2645 u116 116),Z3619⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5421 u36 36),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1799,Z6767,Z1799,Z1799⟩,(R u113 Z2958 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4652 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5838 u42 42) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2212,(R Z7191 u94 94),Z2212,Z2212⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z346 79),(R Z5076 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z6203,Z1388,Z1388⟩,(R u112 Z2493 112),Z3455⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,Z6539,Z1520,Z1520⟩,(R u118 (R u113 Z2733 113) 118),Z3666⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5521,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1868 u116 116),(R Z6826 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3013,Z3880⟩⟩,⟨⟨⟨Z162,(R (R (R Z4921 u76 76) u84 84) u86 86),Z162,Z162⟩,⟨Z1288,Z5958,Z1288,Z1288⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z7254 u116 116),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5150 u36 36) u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,Z6255,Z1405,Z1405⟩,(R u113 Z2530 113),Z3524⟩,⟨⟨(R u15 Z728 15),(R (R Z5330 u36 36) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,Z6611,Z1629,Z1629⟩,(R u118 (R Z2805 u86 86) 118),Z3725⟩,⟨⟨(R Z967 u84 84),(R (R Z5591 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1918,(R Z7042 u94 94),Z1918,Z1918⟩,(R u127 Z3061 127),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4342 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),(R (R Z5732 u42 42) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z7109,Z2015,Z2015⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z239 65),(R Z4977 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z6103,Z1308,Z1308⟩,⟨(R Z2342 u111 111),(R Z7392 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z6334,Z1447,Z1447⟩,(R u113 Z2577 113),Z3591⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5383 u42 42) u86 86) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1759 u106 106),(R Z6737 u94 94),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2912,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),(R Z5781 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),Z7151,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z6167,Z1343,Z1343⟩,⟨(R u112 Z2377 112),(R Z7642 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩,⟨⟨Z618,(R (R Z5258 u36 36) u84 84),Z618,Z618⟩,⟨Z1508,Z6490,Z1508,Z1508⟩,Z2662,Z3635⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5457 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,Z6775,Z1812,Z1812⟩,(R Z2986 u42 42),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4672 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R (R Z5844 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2223,(R Z7216 u94 94),Z2223,Z2223⟩,(R Z3226 u94 94)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z5095 u42 42) u106 106),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1393,Z6215,Z1393,Z1393⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),Z3463⟩,⟨⟨(R Z692 u6 6),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1553,Z6554,Z1553,Z1553⟩,(R u113 Z2745 113),Z3691⟩,⟨⟨Z917,Z5533,Z917,Z917⟩,⟨Z1873,(R Z6835 u94 94),Z1873,Z1873⟩,(R Z3017 u106 106),Z3978⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4927 u36 36) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1292,Z5978,Z1292,Z1292⟩,⟨Z2276,(R Z7280 u116 116),Z2276,Z2276⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5158 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,Z6271,Z1409,Z1409⟩,(R u113 Z2535 113),Z3534⟩,⟨⟨(R u15 Z734 15),(R (R Z5342 u36 36) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u88 Z1650 88),Z6626,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u63 Z2826 63),Z3730⟩,⟨⟨Z974,(R (R Z5635 u42 42) u106 106),Z974,Z974⟩,⟨(R u40 Z1925 40),Z7052,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3071,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4444 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R Z5753 u36 36),Z1075,Z1075⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7115 u116 116),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3124⟩,⟨⟨(R u70 Z284 70),(R Z4989 u76 76),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1318,Z6118,Z1318,Z1318⟩,⟨(R Z2347 u111 111),(R Z7440 u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u79 Z551 79),(R Z5226 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z6347,Z1491,Z1491⟩,(R u49 Z2597 49),Z3602⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,(R u113 Z2940 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4570 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5800 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2109,Z7173,Z2109,Z2109⟩,Z3196⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z6182,Z1369,Z1369⟩,⟨(R u112 Z2389 112),(R Z7693 u94 94),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3412⟩,⟨⟨(R u79 Z645 79),(R Z5267 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R Z6499 u94 94),Z1512,Z1512⟩,(R Z2671 u36 36),Z3642⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5491 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z6782 u94 94),Z1817,Z1817⟩,Z2992,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4770 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,(R (R Z5852 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2235,Z7228,Z2235,Z2235⟩,(R u63 Z3235 63)⟩,⟨⟨Z406,Z5114,Z406,Z406⟩,⟨Z1397,(R Z6223 u116 116),Z1397,Z1397⟩,(R u49 Z2515 49),Z3493⟩,⟨⟨(R u70 Z702 70),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6566,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u118 Z2791 118),Z3699⟩,⟨⟨Z939,(R Z5545 u36 36),Z939,Z939⟩,⟨Z1894,Z6847,Z1894,Z1894⟩,(R u63 Z3025 63),Z4020⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4941 u76 76) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1296,Z5991,Z1296,Z1296⟩,⟨Z2300,Z7297,Z2300,Z2300⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5176 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,(R Z6282 u116 116),Z1413,Z1413⟩,Z2541,Z3540⟩,⟨⟨(R u15 Z739 15),(R (R Z5353 u36 36) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6663 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2841 127),Z3745⟩,⟨⟨Z984,(R (R Z5656 u42 42) u106 106),Z984,Z984⟩,⟨Z1955,(R Z7065 u116 116),Z1955,Z1955⟩,Z3094,Z4180⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20630 ok20630)
