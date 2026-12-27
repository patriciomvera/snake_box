import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s12781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 134148203675684) (lf 90117) (lf 90117)) (lf 9224227824150619963546) (lf 138555110105330) (lf 14362001460)) (node (node (lf 13892706443) (lf 129755660517446) (lf 13892706443) (lf 13892706443)) (lf 51132458639373) (lf 2056383) (lf 109956263641140)) (node (lf 14832328853) (lf 68725987057749) (lf 3162443) (lf 122608163455012)) (node (lf 1433647) (lf 16577781959) (lf 15033983072) (lf 1062957271447273480))) (node (node (node (lf 2483101701) (lf 13288128550) (lf 2483101701) (lf 2483101701)) (lf 1564855) (lf 8389615707) (lf 13422362688)) (node (lf 10403094675) (lf 15034073288) (lf 17249018081) (lf 1008916274136809536)) (node (lf 1319055) (lf 1843297) (lf 3408225) (lf 1098983323848310826)) (node (lf 1089973376418857106) (lf 15772246187) (lf 10201169944) (lf 76969572352012))) (node (node (node (lf 40133852274697) (lf 13288128568) (lf 40133852274697) (lf 40133852274697)) (lf 97926681115941660810297348) (lf 114852675792889672658288700) (lf 15033172044)) (node (lf 3691192343) (lf 64327672045651) (lf 3326229) (lf 1008926169741606988)) (node (lf 6509830161) (lf 1876163) (lf 3539313) (lf 14966882372)) (node (lf 33538661720085) (lf 16040943791) (lf 819738699360550936) (lf 108861046964236))) (node (node (node (lf 1155085) (lf 129754989428796) (lf 1155085) (lf 1155085)) (lf 1663051) (lf 9445872513899808129212) (lf 16912449648)) (node (lf 10330428900450345598984) (lf 104576584825608357357961242) (lf 3162419) (lf 122605478903828)) (node (lf 10773348927598900822020) (lf 7852564549) (lf 89620398735384) (lf 76969572139016)) (node (lf 66524279136281) (lf 16443662515) (lf 83570400591896) (lf 9002857866071852417044)))) (node (node (node (node (lf 1138821) (lf 13153894436) (lf 1138821) (lf 1138821)) (lf 68723839311931) (lf 2023543) (lf 16643981364)) (node (node (lf 1187857) (lf 8707854105766852788298) (lf 1187857) (lf 1187857)) (lf 1695823) (lf 9445859000902036996286) (lf 138546787221556)) (node (lf 12684796045) (lf 15101305051) (lf 3408207) (lf 1564708)) (node (lf 1071961176664260750) (lf 136354878750920) (lf 5637693492) (lf 14093533192))) (node (node (node (lf 2483200005) (lf 11945836594) (lf 2483200005) (lf 2483200005)) (lf 11806492703664705568800) (lf 16980599003) (lf 15033172032)) (node (lf 14161207443) (lf 15034024080) (lf 3285391) (lf 109956800544840)) (node (lf 1564827) (lf 1585337444088922144) (lf 3514795) (lf 909832140035276850)) (node (lf 64325255864371) (lf 13429788191944845590604) (lf 136349643374616) (lf 9395699724))) (node (node (node (lf 1138699) (lf 14093533240) (lf 1138699) (lf 1138699)) (lf 1026930679425286276) (lf 139105067245757) (lf 123159127523406)) (node (lf 10268893319) (lf 64327672045637) (lf 3195173) (lf 981902372551442516)) (node (lf 1843361) (lf 1892547) (lf 3424633) (lf 1004418179181199434)) (node (lf 1499191) (lf 1076488969238724782) (lf 837753097870065688) (lf 9002920912068589207564))) (node (node (node (lf 1207006482449645572) (lf 8117477227315245695044) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 120410416439435) (lf 1007735) (lf 1116988373153087534)) (node (lf 10738671766) (lf 138003542139083) (lf 3277117) (lf 1004410478975811604)) (node (lf 56628540137479) (lf 2007269) (lf 1335348) (lf 1062926485121237000)) (node (lf 66524816023577) (lf 16846315699) (lf 11677368366) (lf 8707773011286746021908)))) (node (node (node (node (lf 1138823) (lf 1062960569982205988) (lf 1138823) (lf 1138823)) (lf 16980091067) (lf 16712130743) (lf 12214435894)) (node (node (lf 1187983) (lf 134154512400466) (lf 1187983) (lf 1187983)) (lf 16040714443) (lf 8658067521) (lf 100063074844726)) (node (lf 846764701211852940) (lf 794719) (lf 3227987) (lf 134153237332004)) (node (lf 32439284441139) (lf 16040960235) (lf 9664200720) (lf 1099008059235991560))) (node (node (node (lf 13221601413) (lf 108863597101106) (lf 13221601413) (lf 13221601413)) (lf 614467) (lf 16846250203) (lf 13422395464)) (node (lf 1220629) (lf 102158438002440724053245970) (lf 3293453) (lf 9298276015816687157320)) (node (lf 1826967) (lf 843877) (lf 3244397) (lf 1062954527366152242)) (node (lf 64324987412517) (lf 16913375466) (lf 8264925054926368129048) (lf 7453331359479384997900))) (node (node (node (lf 9597722763) (lf 1062970465587003448) (lf 9597722763) (lf 9597722763)) (lf 8486466157489772093634) (lf 141304224522429) (lf 917588)) (node (lf 12282159239) (lf 12618104422856248573974) (lf 3326245) (lf 105012755988492)) (node (lf 303139) (lf 1925283) (lf 3219847) (lf 14966997074)) (node (lf 135252682399922) (lf 202318730371180) (lf 83570400428056) (lf 81367618846740))) (node (node (node (lf 79174300680324) (lf 120959433146436) (lf 79174300680324) (lf 79174300680324)) (lf 1053962173196812426) (lf 2105595) (lf 1135007169977434164)) (node (lf 1269899) (lf 9224371956933029609626) (lf 3473729) (lf 14966489108)) (node (lf 10994736874783047434250) (lf 16443547845) (lf 1335360) (lf 311304)) (node (lf 94905178124558541550665754) (lf 68727597867061) (lf 123156980039726) (lf 846774590507466788)))) (node (node (node (node (lf 1597579) (lf 107756703383590) (lf 1597579) (lf 1597579)) (lf 516155) (lf 13872528070710259515448) (lf 138550679928886)) (node (lf 3422724115) (lf 15101190345) (lf 8657969217) (lf 900822184887844922)) (node (lf 990895282853150860) (lf 1843423) (lf 3424599) (lf 882810541734133802)) (node (lf 102816619585683) (lf 16040943819) (lf 10200973336) (lf 76969572335628))) (node (node (node (lf 4765048839) (lf 909834881834975288) (lf 4765048839) (lf 4765048839)) (lf 1663171) (lf 70926889558125) (lf 138551887888456)) (node (lf 10268876947) (lf 1089988771729391762) (lf 3490065) (lf 123151745450060)) (node (lf 2214797329) (lf 106994141370981130044981282) (lf 3441009) (lf 12819333180)) (node (lf 64325524332597) (lf 7584211023) (lf 83567984410648) (lf 107761535320076))) (node (node (node (lf 13624270987) (lf 8707746011679214305340) (lf 13624270987) (lf 13624270987)) (lf 1646665) (lf 139104127525053) (lf 14630649946)) (node (lf 1253401) (lf 1108007568553853078) (lf 3162411) (lf 14966423564)) (node (lf 1400995) (lf 1876069) (lf 3408255) (lf 15839256684)) (node (lf 31339772813337) (lf 7718199347) (lf 1116976278525280280) (lf 97866467393556))) (node (node (node (lf 9731956875) (lf 9003074065242245660740) (lf 9731956875) (lf 9731956875)) (lf 59929625469003) (lf 2105535) (lf 5100798004)) (node (lf 14698111115) (lf 68725987057755) (lf 3178821) (lf 1098983322371915796)) (node (lf 1053944579064422562) (lf 1958119) (lf 1597516) (lf 129749620293640)) (node (lf 138001260109995) (lf 112434676543674628493180980) (lf 13422362676) (lf 107756703383588))))) (node (node (node (node (node (lf 155655) (lf 12616957988) (lf 155655) (lf 155655)) (lf 9224227823600260169882) (lf 136355885498596) (lf 14630469684)) (node (node (lf 11745222791) (lf 134153707094086) (lf 11745222791) (lf 11745222791)) (lf 59928551661581) (lf 2023663) (lf 109956800512052)) (node (lf 10805747853) (lf 68725987057741) (lf 3244363) (lf 107764957872164)) (node (lf 11142328850567594852366) (lf 2040039) (lf 1597552) (lf 13288128520))) (node (node (node (lf 4630585349) (lf 14764703782) (lf 4630585349) (lf 4630585349)) (lf 1564847) (lf 8255135803) (lf 622656)) (node (lf 12013707411) (lf 13826064528) (lf 3162371) (lf 1135017065582231616)) (node (lf 1564833) (lf 1585337444088922204) (lf 3440993) (lf 122607492333618)) (node (lf 8929061901273685835922) (lf 9224444023324234301610) (lf 113259898847256) (lf 882782497342423052))) (node (node (node (lf 9739988966106397196292) (lf 1062958370958917688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 97926681115943859833552900) (lf 114852675792889672121417788) (lf 917580)) (node (lf 5838675991) (lf 64327135158341) (lf 3424537) (lf 1135026961187029068)) (node (lf 6510092321) (lf 1876131) (lf 3277173) (lf 1062972120760156228)) (node (lf 64325524299813) (lf 16040911055) (lf 819738700165857304) (lf 111060070252556))) (node (node (node (lf 1206973497100812292) (lf 134153036005436) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 50033081294923) (lf 9335178535360133824700) (lf 95661807009838)) (node (lf 87971199107220) (lf 104576584825608357357895706) (lf 3424567) (lf 860280997248581652)) (node (lf 30239724199943) (lf 7852564517) (lf 1008895936929988632) (lf 882782497342062600)) (node (lf 35737953542169) (lf 16577880275) (lf 1008889886931681304) (lf 7453367392674450538516)))) (node (node (node (node (lf 1204357) (lf 1062957271447273508) (lf 1204357) (lf 1204357)) (lf 68723570860085) (lf 8121147479) (lf 16912449588)) (node (node (lf 1224996691971784716) (lf 9003074068540780544074) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 12322920488879339945998) (lf 2105473) (lf 113255335444532)) (node (lf 14832279693) (lf 16980353243) (lf 3440975) (lf 1826852)) (node (lf 1433745) (lf 7315742795) (lf 123156241842240) (lf 14764703752))) (node (node (node (lf 4630683653) (lf 1098976173398360114) (lf 4630683653) (lf 4630683653)) (lf 1597507) (lf 16980598971) (lf 917568)) (node (lf 12013756563) (lf 50033618231379) (lf 3318163) (lf 109958679658568)) (node (lf 1826971) (lf 17248821469) (lf 3539297) (lf 1004413779524010034)) (node (lf 33538661834789) (lf 138554371817700) (lf 138548666662936) (lf 990868890009927692))) (node (node (node (lf 2885787659) (lf 14764703800) (lf 2885787659) (lf 2885787659)) (lf 125357547602052) (lf 139105067180221) (lf 136353267253326)) (node (lf 12282175639) (lf 51132995510293) (lf 3227941) (lf 1564767)) (node (lf 10805780625) (lf 1892515) (lf 3449251) (lf 13557555274)) (node (lf 31339772796967) (lf 202317723713644) (lf 83567984508952) (lf 129751768203276))) (node (node (node (lf 1207006482650996740) (lf 8707773037675025088580) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1053962173398212802) (lf 1007727) (lf 100061195714612)) (node (lf 10738671764) (lf 121510733373595) (lf 3350935) (lf 909832138022010900)) (node (lf 10847144907794593103878) (lf 1876165) (lf 548916) (lf 9932275720)) (node (lf 1531963) (lf 16309182643) (lf 11677466670) (lf 8707809040083765051412)))) (node (node (node (node (lf 1204359) (lf 14764703780) (lf 1204359) (lf 1204359)) (lf 16912982202) (lf 16577880279) (lf 12214501430)) (node (node (lf 1187981) (lf 134155183489116) (lf 1187981) (lf 1187981)) (lf 13893197967) (lf 8658034801) (lf 100061195894838)) (node (lf 990879889287708812) (lf 778331) (lf 3277139) (lf 134155384815652)) (node (lf 63225878470707) (lf 16846266603) (lf 9664299024) (lf 7231790286609372577804))) (node (node (node (lf 13221666949) (lf 134152364916786) (lf 13221666949) (lf 13221666949)) (lf 680003) (lf 16846119099) (lf 123158724870216)) (node (lf 10182836929063844724740) (lf 102158438020455122562727954) (lf 3326221) (lf 113255335444556)) (node (lf 1564815) (lf 876645) (lf 3342701) (lf 122608163455032)) (node (lf 64324987412501) (lf 138554371817700) (lf 9150368770466037219352) (lf 103363488743436))) (node (node (node (lf 10403029131) (lf 1099008059235991608) (lf 10403029131) (lf 10403029131)) (lf 7896134315035445444742) (lf 139104664527069) (lf 16643981396)) (node (lf 14429642887) (lf 1108007568553951430) (lf 3162407) (lf 1004410478438940684)) (node (lf 319523) (lf 1990851) (lf 3391869) (lf 1062972121699680338)) (node (lf 1107989974220161174) (lf 1990771) (lf 900803493458673688) (lf 846758097832935444))) (node (node (node (lf 3154255887) (lf 129755526299716) (lf 3154255887) (lf 3154255887)) (lf 51132458688581) (lf 2105591) (lf 900822184887795764)) (node (lf 1532059) (lf 1810525) (lf 3506497) (lf 990896931314827284)) (node (lf 10994736881380117200906) (lf 7449927719) (lf 1597504) (lf 11945787400)) (node (lf 103916399648939) (lf 66528305913909) (lf 12214255668) (lf 11945787428)))) (node (node (node (node (lf 1597587) (lf 458790) (lf 1597587) (lf 1597587)) (lf 516151) (lf 16712130805) (lf 12482773050)) (node (lf 5570207763) (lf 13893181585) (lf 8657838145) (lf 9298059835337991585850)) (node (lf 188431) (lf 1827035) (lf 3490135) (lf 945860936517435434)) (node (lf 837769598262853778) (lf 16040943787) (lf 100065759117336) (lf 882782497342259212))) (node (node (node (lf 13355835527) (lf 13153894456) (lf 13355835527) (lf 13355835527)) (lf 1728707) (lf 68727329366077) (lf 13825065036)) (node (lf 10268876933) (lf 1089990970752647314) (lf 3178773) (lf 7516880972)) (node (lf 4362346521) (lf 1892581) (lf 3457393) (lf 1099000917242314812)) (node (lf 31339638464533) (lf 7584210991) (lf 1008889885857579032) (lf 8117450174931155845132))) (node (node (node (lf 13624369291) (lf 9002893916859104002108) (lf 13624369291) (lf 13624369291)) (lf 40136939708425) (lf 9445872513900345131228) (lf 15033303136)) (node (lf 31337759285257) (lf 1794139) (lf 3195179) (lf 1062972117002059788)) (node (lf 1466531) (lf 7852630117) (lf 3506559) (lf 15839518828)) (node (lf 66524279136309) (lf 16577896691) (lf 927825091759816728) (lf 846758097833099284))) (node (node (node (lf 9731956871) (lf 111063962566726) (lf 9731956871) (lf 9731956871)) (lf 51132458688525) (lf 2056439) (lf 5637668916)) (node (lf 14698373275) (lf 51133398294605) (lf 3260741) (lf 1099000914557960212)) (node (lf 1053937981793255562) (lf 2023655) (lf 13826023502) (lf 12616957960)) (node (lf 7010609527555859234970) (lf 139104933028083) (lf 622644) (lf 108856349229092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1098981670956531748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1548349) (lf 138554908754148) (lf 15033172020)) (node (node (lf 13892706439) (lf 9003074066341757288518) (lf 13892706439) (lf 13892706439)) (lf 59929625468941) (lf 2023647) (lf 1135017065582231604)) (node (lf 14832378005) (lf 68725718556749) (lf 3391821) (lf 111063492804644)) (node (lf 11745452175) (lf 2040037) (lf 16912769148) (lf 13556596744))) (node (node (node (lf 2483134469) (lf 11408965674) (lf 2483134469) (lf 2483134469)) (lf 96718788228421268288241696) (lf 16980599027) (lf 13825065024)) (node (lf 14161191059) (lf 15034073232) (lf 3187075) (lf 123151745384512)) (node (lf 1826977) (lf 12987084341976450695200) (lf 3473761) (lf 1004406082942500914)) (node (lf 33538930286643) (lf 1941613) (lf 123155503644696) (lf 891789696731381772))) (node (node (node (lf 9740205138888510980100) (lf 13556596792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125357748953282) (lf 139105067245805) (lf 16643981388)) (node (lf 5838921751) (lf 46734814781461) (lf 3490073) (lf 1135030259721961548)) (node (lf 1319065) (lf 1925351) (lf 3309941) (lf 1098986074036666436)) (node (lf 64325524299797) (lf 16040911023) (lf 8264961083723387158552) (lf 8117477196528920117260))) (node (node (node (lf 9887797105876965343236) (lf 108864805060676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 99740291179273090748661770) (lf 9445872510601273245884) (lf 95663149187118)) (node (lf 87971199107220) (lf 121510733439179) (lf 3391803) (lf 860285395295158292)) (node (lf 56628540203047) (lf 6778560549) (lf 11678277678) (lf 909804095508938760)) (node (lf 66524816023605) (lf 16577880243) (lf 9298167903037351002136) (lf 107762072190996)))) (node (node (node (node (lf 1335429) (lf 1098986069003108388) (lf 1335429) (lf 1335429)) (lf 68723839311925) (lf 7986667575) (lf 12214337590)) (node (node (lf 1224996691971784712) (lf 120960372670546) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 12322920488879339913230) (lf 8658067577) (lf 100060658925622)) (node (lf 14832607381) (lf 16980386013) (lf 3490127) (lf 120959097602084)) (node (lf 1425552) (lf 7315742763) (lf 83572547584016) (lf 15838576648))) (node (node (node (lf 4630814725) (lf 9002857882564526833714) (lf 4630814725) (lf 4630814725)) (lf 565315) (lf 16846315739) (lf 16643981376)) (node (lf 14161240211) (lf 50033483997203) (lf 3211529) (lf 1117002666804412488)) (node (lf 1237135) (lf 15101304993) (lf 3162467) (lf 12819251250)) (node (lf 64325524299827) (lf 138554371817700) (lf 783709901536215064) (lf 1062926485121597452))) (node (node (node (lf 5033271307) (lf 15838576696) (lf 5033271307) (lf 5033271307)) (lf 47834058006599) (lf 139105067049149) (lf 14630469716)) (node (lf 14429659287) (lf 64327135043605) (lf 3260709) (lf 1826824)) (node (lf 15100813465) (lf 1990891) (lf 3539321) (lf 14966931530)) (node (lf 93696104730989123407855638) (lf 1657395039200723052) (lf 981868287690801176) (lf 8707854071681992327180))) (node (node (node (lf 9731940491) (lf 9002920942854914785348) (lf 9731940491) (lf 9731940491)) (lf 981897982089117834) (lf 974959) (lf 1008906378532012084)) (node (lf 6107389979) (lf 120410684874907) (lf 3408193) (lf 1004413777510744084)) (node (lf 10847144912192639614982) (lf 16443613413) (lf 12215148598) (lf 3758391304)) (node (lf 33539064487979) (lf 2007157) (lf 11677564974) (lf 134150351650836)))) (node (node (node (node (lf 1204363) (lf 16375513124) (lf 1204363) (lf 1204363)) (lf 1564735) (lf 16577650871) (lf 123157516910646)) (node (node (lf 1319057) (lf 134156257230956) (lf 1319057) (lf 1319057)) (lf 16040714439) (lf 8658034753) (lf 1116992771199696950)) (node (lf 990895282853200012) (lf 778327) (lf 3359063) (lf 1564710)) (node (lf 92487031301390908245950482) (lf 15906726091) (lf 123154966773776) (lf 7453151215494289850380))) (node (node (node (lf 2617319431) (lf 12616958008) (lf 2617319431) (lf 2617319431)) (lf 1614019) (lf 9298289549712696230074) (lf 13422690376)) (node (lf 83418980840614172431630340) (lf 1089990970954113218) (lf 3375377) (lf 117653516222540)) (node (lf 1826959) (lf 876647) (lf 3285391) (lf 1564728)) (node (lf 33538930286629) (lf 16913375460) (lf 9297942723055982067736) (lf 8707709956493916209164))) (node (node (node (lf 11476770955) (lf 7453367414664683094076) (lf 11476770955) (lf 11476770955)) (lf 8486430125394151096454) (lf 139104664527037) (lf 16912449620)) (node (lf 14429905047) (lf 999917328870719638) (lf 3211559) (lf 945860934504169484)) (node (lf 352291) (lf 1990819) (lf 3416479) (lf 14765514844)) (node (lf 135252682399894) (lf 7852679251) (lf 900803493995544600) (lf 9932406804))) (node (node (node (lf 5301739535) (lf 134153572876356) (lf 5301739535) (lf 5301739535)) (lf 59928551710789) (lf 2105583) (lf 102260219002932)) (node (lf 1794203) (lf 53332555817045) (lf 3522881) (lf 1062954525352886292)) (node (lf 102816082649227) (lf 7986798631) (lf 13423370312) (lf 107756703383560)) (node (lf 103916399648923) (lf 68727329169461) (lf 12482723892) (lf 1098976173398310948)))) (node (node (node (node (lf 7158066364012550996100) (lf 129749620293670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 516143) (lf 17249018101) (lf 12482871354)) (node (lf 5570453523) (lf 15101190289) (lf 17249050873) (lf 102260219150394)) (node (lf 1319067) (lf 1827031) (lf 3391835) (lf 12819185706)) (node (lf 1089973376620322978) (lf 16846250187) (lf 10201071640) (lf 909804095509135372))) (node (node (node (lf 13355901063) (lf 990899676335603768) (lf 13355901063) (lf 13355901063)) (lf 1613893) (lf 68726792364093) (lf 688204)) (node (lf 83572884127876) (lf 8929206034056095482002) (lf 3277077) (lf 136347495596108)) (node (lf 6509830169) (lf 1925349) (lf 3482023) (lf 945863686705791044)) (node (lf 64325255864357) (lf 7449731119) (lf 83570400329752) (lf 8707745985290935238668))) (node (node (node (lf 13624500363) (lf 108864268189756) (lf 13624500363) (lf 13624500363)) (lf 1646791) (lf 9445872513900345131196) (lf 138553498501216)) (node (lf 10330320810210796666888) (lf 51133398278219) (lf 3309867) (lf 1098983321835044876)) (node (lf 1315106070263537698) (lf 7315693637) (lf 13087408144) (lf 16376127604)) (node (lf 35737953558553) (lf 16846332147) (lf 963853888913047576) (lf 9932570644))) (node (node (node (lf 13892722831) (lf 115462009143366) (lf 13892722831) (lf 13892722831)) (lf 59928551710733) (lf 2056431) (lf 123151745286196)) (node (lf 10403094669) (lf 68725718605909) (lf 3293509) (lf 122607492284452)) (node (lf 1053944578863022218) (lf 1892551) (lf 1335380) (lf 909834881834975240)) (node (lf 9224227824150620029098) (lf 139104933028069) (lf 13825065012) (lf 458788))))) (node (node (node (node (node (lf 1106053) (lf 909834881834975268) (lf 1106053) (lf 1106053)) (lf 35738222026805) (lf 138555110105316) (lf 917556)) (node (node (lf 13892968591) (lf 129755928952906) (lf 13892968591) (lf 13892968591)) (lf 12249124504285601103884) (lf 1827007) (lf 5637767220)) (node (lf 14832377997) (lf 139103322218715) (lf 3359055) (lf 115461539381284)) (node (lf 16040452267) (lf 2040009) (lf 16913031292) (lf 1062960569982205960))) (node (node (node (lf 4630618117) (lf 846774590507515954) (lf 4630618117) (lf 4630618117)) (lf 11806492703664705601568) (lf 16980599019) (lf 688192)) (node (lf 12013723795) (lf 123159128375440) (lf 3252619) (lf 136347495530560)) (node (lf 1269911) (lf 12987084341976450695200) (lf 3490145) (lf 882810542271004722)) (node (lf 31339638579237) (lf 68727060930637) (lf 10201464856) (lf 909804095509299212))) (node (node (node (lf 9740205143286557491204) (lf 1062960569982206008) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 109964384813188) (lf 139105067245789) (lf 16912449612)) (node (lf 10268893331) (lf 64327135158293) (lf 3178789) (lf 1135043453861691468)) (node (lf 1319057) (lf 1990887) (lf 3252619) (lf 13289119814)) (node (lf 64324987297813) (lf 16040714415) (lf 819738702581776408) (lf 8707773006888699510796))) (node (node (node (lf 1207006482650996746) (lf 111063828348996) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 99740291233316286277107722) (lf 1056879) (lf 1135002771930906670)) (node (lf 10268885140) (lf 138003542139091) (lf 3440955) (lf 882810540257738772)) (node (lf 56628003266567) (lf 1941733) (lf 13087653934) (lf 9395339272)) (node (lf 66524279119897) (lf 16846315731) (lf 1134990677303492632) (lf 8707745989688981749780)))) (node (node (node (node (lf 1597573) (lf 13288128548) (lf 1597573) (lf 1597573)) (lf 1423205656064114740) (lf 16712130775) (lf 109963377180726)) (node (node (lf 1224996691971768328) (lf 129756465823826) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 13893198023) (lf 8658067553) (lf 1008906378532094006)) (node (lf 14832607373) (lf 138553499295962) (lf 3162451) (lf 129755190755364)) (node (lf 1466419) (lf 7181262891) (lf 9664102416) (lf 16375513096))) (node (node (node (lf 10000375941) (lf 107764085456946) (lf 10000375941) (lf 10000375941)) (lf 581699) (lf 16846315707) (lf 16912449600)) (node (lf 14161436819) (lf 50033618214931) (lf 3244301) (lf 1135017065582329928)) (node (lf 1564823) (lf 1153045214564941984) (lf 3178861) (lf 990896933328093234)) (node (lf 29140480991253) (lf 15906717924) (lf 783709902341521432) (lf 7231970430594467725324))) (node (node (node (lf 5033517067) (lf 16375513144) (lf 5033517067) (lf 5033517067)) (lf 47834057990151) (lf 141304224653501) (lf 15033172052)) (node (lf 12282159251) (lf 12618104422856248672278) (lf 3309861) (lf 860268902083624972)) (node (lf 15100813457) (lf 1925315) (lf 3187075) (lf 14094426194)) (node (lf 104465887019158) (lf 202318730371182) (lf 1008889885857677336) (lf 9003074034455920082956))) (node (node (node (lf 9731940485) (lf 115461874925636) (lf 9731940485) (lf 9731940485)) (lf 1053955576127045770) (lf 115457138689183988937637950) (lf 100063074762804)) (node (lf 1269907) (lf 9224371956933029675162) (lf 3440961) (lf 12819005460)) (node (lf 58827831894059) (lf 15906676933) (lf 12483584058) (lf 294920)) (node (lf 67623924949035) (lf 68727597867093) (lf 11677630510) (lf 97860293378084)))) (node (node (node (node (lf 1335435) (lf 1099008059235991588) (lf 1335435) (lf 1335435)) (lf 532543) (lf 9150697582724241866934) (lf 136351656640566)) (node (lf 1204243) (lf 8781650092016033906830) (lf 8657969249) (lf 963870381587464246)) (node (lf 990895282450497676) (lf 778319) (lf 3408215) (lf 860285396771553322)) (node (lf 92487031319405306755432466) (lf 15906726059) (lf 1008885487811166224) (lf 8707529812508821061644))) (node (node (node (lf 4764803079) (lf 1098981670956531768) (lf 4764803079) (lf 4764803079)) (lf 1630403) (lf 2072701) (lf 136352864600136)) (node (lf 10182981059645083369476) (lf 981902380672499858) (lf 3457297) (lf 119852807913548)) (node (lf 8191210140627507527822) (lf 942187) (lf 3375473) (lf 1826872)) (node (lf 33538930286613) (lf 1957999) (lf 83567179104280) (lf 7453367388276404027404))) (node (node (node (lf 13624254603) (lf 107764756545596) (lf 13624254603) (lf 13624254603)) (lf 8486466154191170060422) (lf 139104664395965) (lf 123159664394326)) (node (lf 7896026202252887867526) (lf 1108007568553951382) (lf 3309863) (lf 12818939916)) (node (lf 417827) (lf 8929278100447367282850) (lf 3383707) (lf 14967079004)) (node (lf 35737953558581) (lf 7852679219) (lf 1008889885857775640) (lf 1098959680723779604))) (node (node (node (lf 5301985295) (lf 8707854102468317904964) (lf 5301985295) (lf 5301985295)) (lf 42336231399437) (lf 2105567) (lf 109955995140148)) (node (lf 14698111123) (lf 53332555817037) (lf 3547567) (lf 1062972117538930708)) (node (lf 837765199679471754) (lf 6912794663) (lf 1335372) (lf 458760)) (node (lf 103916399583387) (lf 112434528969722038816768052) (lf 524340) (lf 103358120001572)))) (node (node (node (node (lf 872488965) (lf 13153894438) (lf 872488965) (lf 872488965)) (lf 1564859) (lf 140754200477940) (lf 138550948364346)) (node (lf 10134659219) (lf 15101141137) (lf 17249050849) (lf 109956263641152)) (node (lf 1319063) (lf 1827023) (lf 3318163) (lf 990896932791222314)) (node (lf 1089971177395601554) (lf 16846250155) (lf 109961363914776) (lf 1062926485121433612))) (node (node (node (lf 108861718642823) (lf 1062957271447273528) (lf 108861718642823) (lf 108861718642823)) (lf 97926681079912863791333380) (lf 114852675792889672658419804) (lf 14362001484)) (node (lf 1237015) (lf 51132995625029) (lf 3293461) (lf 138546787287116)) (node (lf 4362346513) (lf 1990885) (lf 3506545) (lf 13154902084)) (node (lf 64325255864341) (lf 16040943823) (lf 1134990677303001112) (lf 9002893890470824935436))) (node (node (node (lf 7453250302387237781643) (lf 8707773033276978577468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1646789) (lf 9445872513900345000124) (lf 16643981424)) (node (lf 10330428900450345598996) (lf 67626072694859) (lf 3506479) (lf 105013292859412)) (node (lf 1315106069256880132) (lf 7315693605) (lf 10939990040) (lf 16376389748)) (node (lf 66524816023607) (lf 16443662547) (lf 1008889885857841176) (lf 1098959680723943444))) (node (node (node (lf 11745222795) (lf 120959567364166) (lf 11745222795) (lf 11745222795)) (lf 59929625468997) (lf 2056415) (lf 7516717108)) (node (lf 12684845205) (lf 53332555767885) (lf 3342661) (lf 105015977410596)) (node (lf 8633913991695749628042) (lf 16040911047) (lf 15033720928) (lf 13153894408)) (node (lf 9224227824150620029082) (lf 1135043461982863588) (lf 688180) (lf 129749620293668))))))
set_option maxRecDepth 524288 in
private def p12781 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129a0c1c217045105ce10e818282ab05540b9417182aa05c20b6c15302d905ae0a9816a832f08c4132416182a205820abc157032d089610b8224847f08b411f4243845a090a119c23305610b8e18982e285170c5c14544f589ee13d2275c5290a1912e629484b8898b14a426244d189d61342259c4eb096512c628f84b08a6b14f429d45198a961462296c5550aa514762aa851c8a0b155428244e58aaa139228ac5570a29141e2ab85068a1f14d42a144e98a6a13a2281c5470a0512be2a384ae864b153c19240058a9e0012251c54f0a1d11be2ac846e8673156c23743258a5a0ce2002c4a300090c56019824a859f0c5416742d1862a0b42146c3170519099e1188266856708cc159431186220c92191c3110645233e0a188d283fb087c0fe4897846a225a465c31d119d1ef610f87bc8f8f08ec3e3432782820c9a255c49b095522f61c788ca917308e445e42bd87d60af2298c2390a6122ae11688aa84330d7c45c41f1843207c2456c2391159092611a8248908f0c2c42341898446062214bc31f052d05de0ac817682f705640bd417982b205e2122c235048909b611c826c84d708e4135440782b6101a0e8c22103a1075611081d48407087c10141fb843e07ea0bec15902f9066e0ad819a833f056c0cf42b784760ada12bc23704ad0b6618e82d885af0c7416b41d38442074a0d1c15b034506760ad819c8343056c0d0417f82b205fa12ac23704a9094611b825084a708dc129426f847209ba138c23904e10aee11d82ba85a70c7416942d5863a0b52197c319065d0bbe18d82ee85e30c6c17847f584721fd215ac23b056904660ad811889b700cc26d48d98a46130e2a584c28a3714a428d44e38a96138a46bc0f30221235612084fd0a89020e25f854480ff020c03f801c848308b412048d38622126c19242b984760ae2468c1430f990b86076842305560b820fec42b03f90ca61888328839f088406581ce8a93152c2a447c984ea0a0c3e442b987d602bc15c47cd8622126c19284c9044d07fe10f81fe8f8f029415d42b586360c7415a419582ae0652071c14501c51f1611d80a505711ef621581fe8403087c10047bb843e10ac10043c581e604521e0c3c507820d5a3dbc155009605ca13cc7b704f21eec13a87cc84f31edc13c82730f7909e613c87b78f8e1f1413f87b6919f033416b487784f609dc43b48cd804e232208ec11d024e0392465c155009e05ca464c35d048513f628f84fc918f047409380e8897f147c25f48c5845a0a0445584a709fe130627584c0864f0c4424b832691770d6c45d48c3916a127424444e18a9e1382406c641074e1972075c0eb06c60d7c43c40eb90160d6c40640e781ce047c07542bd815e0af20e6c21b039912ae10b84aa917b015c13645378a6e141a45ac427084a0d5a458c399079122b602b826e905310a418584608aa30eec1e7453180ae09c2297c3670a4f0e541d744c989e612b629485268957050c114409f805e027c00e41f1884603b40f8411987d602bc0cf4117822e047408c44a9867214bc1d444a783660b3404c80b6894b052c074404582be01141acc4c90aa212b20f5c829099e12ac27e835903d620d21acc4cf095613f426684a90a86132c253853106d620ec11687fd005a0da44278367109a0d6421d84a504860ea4456838b108912961b4884f06d620ec1b3884d0ffa0d641a0833d04ea129413f8845109622b413888b105ca0f5442441eb86d620ec1b48367109a07ac3d488b504fe22f245ac36b10760da41b3884d03d61ea4116884f115622d2414c36b107620a43fe48c18126063245fc09300e122b616682c905861f744258849014a0d0419f82c3115922f6087884a917710ec1d4452f8a5e153c296415d82a2057245cc151004a058245bc1510386058245ac1090fb922ce2a385309163070c453c43b07f120a6016835902bd140627e84ab09b3133c0af44a584ea0a0c42280570f5107ae3fe8025109e05441ac8343067e08b414185011162229c0b088290fba070c05181a1106a07ac0f9882500960e340b984d9094a13e4297824307ea0ea2280c283045a0d641a0833f098e133c25284ab0a0213f412188ab05920b0c3ee884b1092029415d82db05ca2114026838b04cd22c60ab835906d21ff442781b102c122be28084a5098e057a456c84905ca0aea455c36100560b3412148a9858e026c05b48a786c6071c0b044bd899a14d425e48a588361074244424980620922050c2390141228e1c58279075102861d0805d04dd027e050809f026d119618f83c7052d118e231847108c920b60ad882c9137226c26c45378aae14da450c54f0a01227e2a784d8913b033409b45138952144a123c235048d092e11a824a9137153c29744db846a0dc412544d589aa154426d44d38a9e134a44cc08f096f14941dac53d096d0ec61da833d0761215606880cf0039031e06480c70039211e21480f505dd089e10b8226880f028c0cf4401880e0cfc200483990760afc424482d81460f840cf482b828a032c07447f581e203d413847f18fe2211c14188388fe309f413b883e8fdf0a0c42a415f82a2057a0d4c7ef105606a440281a710591fbe3f781b9034a06d43fa41a9835206f43f8482b91321fbe41581ad03861fba415c801035620aa44cc7f7104e06c441b48978062092a112c1430449) (ReplayFast.packedGroup 6 0x1b8e22986e28dcb0dbc18a44a98486156c25446e386320c6c18746df86360c7c136826b00120cf412546dd83e6084a2a2c02d0a8905ce03b81728a6b11fc23b8315021a136c1b7845c89e313c40c1446f89ee0f3a211c42308de07c2278c53509e10ade18e831b01490ad61ef82b4814b029415b42bd84760af236ac31b063e1b461ca826a8d9f127c18684e4840310cc07d82008d330df412a44d98962136233ac2dd0d6d19961cb83ae8c9b070436e43a1874209c20cbc04d071609f40cb4273802209ba04ec09d0356055c1398160897f0d94254c02d02c1058e0b1873e84e71384263416389521c2401586d702c61bbc165810f0ea9058e4828365005a058c38b86e3035e12fa0b1c72d02c60d9401682730dde12fe04c86dc84e706c40d786f882c70d9401684bf02c6043c37982730a89058e02787150446193433a81af01321a643328365005a08b40a9816311a51a6611086128ceb087c34c87308c9b0d940168275048613fc2688161035e043c32644bf897e0d94016822d0e521b3c37544bf8da212fc37a873106ca00b40d78161045a19d225fc455097d1b461b2802d0da21b7c26784fd0daa090a159c09d05651b7e1b2802d02bd1b461b2802d045a043c32686cf835e058433ac193098d19361b2802d0e5e09fc2a2c50104850ace1ec82b2895312a439c41938e2a054c10f8221044619ac33a8665032624a2254c4a90dad14c613a838b075112a6384802b095200ac39381ab043e24141e98718897f0db448744a9843e12a429886e5035619d40f684be8a6307042ff44a98e5a06ac25484bf058a0b34165854506ca00b410f85310eb20e2c13a8161099622cc1d485f50a9b08242fb454592461c8438d871f06da2422298c71d12421d2a25fc9050dc512a60d58487843e0f4e0f685f4858f13d42a6418f8e2a054c24084790442088c1f6843b08ba199c25481650ce100ae0c786cf00561b4205bc28f054500ae057821f0442066c462819d012e0f8401582130e0e1c0c36f82c50902121c23c810f108e1c3422d85310e0a0b74326402b8e221c1c38186df058a00ac1e986ff038a0b1c05b83b30e1d0b1e21b83f9097e151205bc2cd0056071416380b70a891d16269816a8d9f063c36783610e051b3e0c7821f04422434388418f831e1b3c1b283630e891b3e36788a68dcf004403846dd9236058236ac27f021e1bca367c6e7005a24ac05780930daa1b3c454873d0db922a60e388a8925b0d9c1c4473d843e088448646e7925602bc0c7873d0dce00a4496892f1153058426784bf897e22a2497c18f0e8924b60e38744914f088c0c642c7858e0f54453492b843e0884462492982ca05bc19243b3867e0eca491c21f04460e5c49149278042057a26ec7b709ba12c448543ab868a0eaa1d9c34d0765249622a89068e8b087c1108745121a1c9a491c05502fd019602580649243087c111851b874201740bf43398a360ce21c7c38f032d247e2ec891d8d2a07740f086a686b30d640af491b899e02de25f80b68a630e5429849198446230248bc36b062924560268913899e12c4034491185ca14c244bc04f071e099a1f5c371112d097e12f824483470dac12240af843e088405783eb0345243e1ca83aa895f12bc0324905843e088c48248cd843e088c466408383be077405a808307ed24361f0819c9217012c03447b783da0e343db44af895e132a484c3df08a61012483c21f0425241602a817692070df412b490187b20274119469988aa084a33bc3df0f8d19ce34c8677041219ca34cc20b041a1a621f2c3e907c923fe0a680cd065e11cc16c48df80ee237a023c02106c606f402388fd86b20582444c13d01be130c2918328910f03ec21982ee80f7128420f407980f201ec00e454f89421392273c54f030513960a4832e89c7138c273446f89ca11ba04fc05502b2027a406c80d0cb521a62058418815b09e4132886905062222054c0ad015204da3e5c8870f9609dc43948fb8b560e9c2d348f9843e03cc09b48f781e60802473c04111cd073606281cc91eb23140d448f380aa0e5c0bd47bb84221eea2a1c1430a851ef607987bc88070f8420144b7828212dc0464119823203dc0cd48f18082038208cc119033a0fa417741f1832207c2462c0a30335073620681cc8a17231428548ef896613fa43bc1d910ed23b626184ef030523ae1b4840291d3156c12040f181de03c400e48e78182038229bc5370515142628e85088f7703cc3dd48e582820ca2471c47308f61182470c069075212cc299426384c6237e1de828a87cb0f942444173877a05ca46ec3d70649236e013806891a700142638160919b0e5c0bc489d863a2272221c491044e110c29684ec919302ec05c801c918b146416848998082023228fc51f079921de0a0804106522364070455b89a213fa047c041011e12de25b832885c7108c13182e28ab30314168455781da0b8a2aac0cb03a9119e07a82f087a30ee414543cb87a2119c1e545538932089a2a7c4b909e5152e0a1849b044e151e27984ad0651150e24d82268a7b0ed404645358a6a0f3a29dc3b9049a0a32294c4f50a81147e27b8328898b1314279450d862213de256853e894f04b4074431791320c9a170c07501190116010804485630c4c170426584fa21da118c283119908a611688c8843b00ac46242178056)) (q (ReplayFast.packedGroup 6 0x54c13a827f0e961d5402b82e504da0a3c3a38377064a085e25d82168e4b0d3415d45d9821a1ce22dcc5b90e11059e1c6835d047a08b438a8153125602bc01586ef0e9e009c025823101360f5427c8005113e0c940b387248b73087c11084a90a3b071c0d886ef0a2f231439645098322209a218c363116d10be1ad81ff085e10121f3c33b068e10121edc3bb092e11bc43543bd87b60f9c28443a98752211c2ec43a983ca07a42dc43578b961a340ec867886970e0c1c28356866b0d2c1a18388858b20ec42482c50fb90cce1a2833d07110cc60ac8188818b0ef40624171871a0ea20b5c33506660cc40b58170866b057c21884c7066a227c0b844318e8a057a07cc51d0a2d03de07c80f6885b0334071437186e2091207bc0f700390f66216843106ad06561ec819490170afc25447378716099a1e1c3fb07fa0f0a356c221082212221d0c05d0741142e006801700e10fc61f2819c87df142c1f3868307e21ab21f3c3ef10150f761f383e309110f6e35f868707e21af2163c3dd07b612220c1c13f092a0b1c0c147358e6e1cd409b44ab893612aa44ac49909551c6e0c1811b09de130c44144e7827e0774476871a811b04fc273808c900f030c4034883827223c2262c4c50b8521ae24b88e48f7b09a414b42478062091a1bfc25106fe0e0424446a38e460e2225ec67309791a6e08e81128a7321d4441878e8a33128419744bd8d46081c34d42d18772124c1e785390a7e146416840b38052058425e80b28e630da41c4834711d50b4627582d08c7317e4310820d0c710eae19d83aa8a9b17d42a6860a806700cc12344df873a09aa255c143095505ce0b988df09d6137a25fc2cd097d10a61d288ce882b0d7c375431388520c4a06ac41501a916261cc873086b708443de418f86b6063a127c35f115d020e0eb8082845f08bc12741938b12064a3fdc8a90ff51c6614a871881bb04f406e450d86f20f221e6c4970a1a0f321c7c38f0b85154e1c785528ab70b2412145298c4e1bcc327438f8a5221aa027c04f071d12fe25f8365005a23a211fc4bf0ab608fa114c2290565223e1ea83f886b300d41ac40e9818e03a2439c873112a0b0c44748d386be0582467c35d01d522a624b846e8fe304ec0f485c28ac7050c09d85628c3f187c2cf45c38932060a26cc36509b1151e0ef81e90b8513de3f884f7079512ae2a384aa914f14a42a9486b89320f32434c25b0f7109e6093812d00be031a132c399052209aa056c279015a0994142828110d505b601c816c88cf0c2423342c7858e21a2194c143065110fe296843e9107096c441443d887a083a3f3c2770fcd00de01b8035104121fe438878b04b621fa1bfc37f04a1222e0a7832e8f9f0cec19e83c880a7014c028813683eb02ac0fa819a85a3102c12687cf05a105ee1cd817a90ef0e6c0bc485f83b21832404c301101121661a3834d0791211e0f1860887ff0ffc0d4481182b60742407c37907111c461c883ae87870f0c3884419891a0fbc20c40dd91b203723dac85f0f6a216230cc1dd0c311fce426883b05061ea2363c0cd09491ac631081dd0c1d16062bf858106ad1abe0d987f28d130fbc220464785fe0c04323450b8d621abc1f986848a131b1c1f9868881db03b42848262818b01dc062850a90170fd4304450b849a10342854809841a019a211c42303d207942cc44238b3a079c2fb43138616119a0f9c1f302f1086e189821a859f0314167421b8436108a285c50b0519201e20582d08ff7125c19447f1892e0c8a3e7c11b0519010e47e80428cab1954181863c8f63078c0ee85f28f4f1fc43d687a304ea1e9a06ac0d503a91d163a284c68f3f084423044d9805a140411f4065804a13640324001804a1364000476d8f1a21cc12d88808c2f202c3cf82771021080e07d82028183030443b44d5827a0ca20edc1db0c2e075c31644c98ff213243b6416b89aa05aa145c27d05151ebe3b7880904b6203a30fc63703d21882264c25b0ff5076e0ed81e50c19089630583a70bf501ae12682d080cf233c2648224800301ac00080668c37186c10682070c3d186e30d820b0c5d1e763d882750f5d1e6e3ce880704fa1e6a3cec28304ea1e723dac2770f691876323861d0412188a3e6c879111609dc3e74733828e0442398c29111590d660108358813b0f6404e408f8272023a326c0250c991c6e09c88e68e1b0de438d44a986ca12a2298c0290e190b8e1ae853084c701dc13140ed81da0b8a397c1410f9908fe1b2823e81a303440ea4231845a08c2112c49b044908fe016823e8e53084c07982028e4f0d9416584a88e4b012c1c681708e470de41bd84888e4303d4177471f807a094a38dc39106ce0d5a38cc37f04a91c5e01d813686b30d6402141a187ca068203ec31f00fa04da06fc13b01bd1c461df8356895300b4254417d80aa05f2387c3d703291c360dd81608e0f00bc05e470580aa05ea381c6ff0db1069e38181a7036a1c92381c73303561c8a37fc319063e024c152431782820c5a022c03500891be621b88e08deb043438046f38286126c0c184c9119d0fae477823e855f0c6418d83eb08ae0c3a127c2af049e001225bc075096d147e24b851e8dd700940af451381460682288c31b063e22e21f5c3eb024a04ac26d81108a07130410b422984ea0e2c28885130a0613ec13380010451) (q (ReplayFast.packedGroup 6 0x210441081cb033e20c2007c005039208d400783530036008c12d883b103e072c0cf882e804700140e4835300361ddc3b881cb033e1dca002c235046e003c3d78023000a063c3b6803702e21dfa002c237046a003c002818f0ed900160118235046e003c3d7823904760d7c01b877f0f121e143bb877102de00e40b6800509ae134c3b384fd098e090c29882bf0ed6042c43f403786be08d4010825b1076207c0b684d3098e234c20a8531036a1ee43f2810910ad008e11a8237001e1ebc11c823b0f0621ec432887d004600dc0bf818f110200140b287c0800b0d940a8822b009a10541278737098e133c00284fd055a090a0bfc235046e219411c887b001e0d041a78275075e1db20b8c2390f0a09d40c7878c801f003c2ba416f804600b43b7401988f611c420f400f8b060d4c1a08019069e08d41a4800f04720ebc2bc817102de15cc2bd849907720f3c29f84ad097213ac1948581053e01c42ae87cb027e01d4045827d07a105c62bc8341069e0ebc2c18353046a0d2411c8567077605fc14f80930b0202b424b82f302e105fe2b3857906820d3c1d7858306a6006411a8349001e08e4038855d015a1f2c1ed817f0b020c342c3416d86ee05b20c7c341069e0eba0bfc3a70af105c62378322829b053428c416f878e08dc11c8087052d05a644688710586224a0b3c0cd05a905960498019001e01c20b1c08708c905861d383cc82bf051447c415d8f36185a0abc391072612220a9c36502a505563f687d503621f62099c1bd036a218a097c12f026607740ec867e82a700b42808240826716f40eb85d0825f19bc2e381e30d2104a646a83f88247082c0c881f109c6073208cc291116102d61ce82e904e102761ee82ba80b30164149826c81070d1c19f838880d30ba426f4063851e0952018c4110aa900ae19e834d080900a604e875501061d6438480690e72018c36b802b0e7e00c41af821f0426042421b86ef0052057c26588b311461d2c02b88be813b018c36b8069021e1ce204bc36b04bd018e11180970e3a012c3848025013a133c2588063015f02240c6409d8e12020c20a8758812f020c3ac8709004a0d7c04b80690e72087c111851b0e96084c026827d0df1020e38480690e7224943ae80830bf601a439c809d015e1d5204ec75d01060d8c466871d0e2a054c10f847902460884179832f013a18142fa856b0be60bdc0b781650c06057408c84c711ba1cb204ec2230bd1025e10f8223071a0e2c38e851b0e95020e10f82210a3901a648c8069040a048c094811080d31c24015873f09b61d7410f8221118a1cb40d5820500561cfc24084790dca1d6422e843b0c1500ae015875901062494034408380d21c24041872d005a0d9401587590e7204cc09780b50356058426384e1113e012c0f68155013a22f419b874f0e96055c1ef82e5012e0aea099c1330e12020c396873900561d64034836d005a0d9411186d711e61c740f6809d0e9e0f7c20241338e12020c3968739035601a4016836500561d64111843708a604bc36b88f302c21c7426681ed09d2083a097c7550e12020c39681ab00d200b41b2848102520a040b0880b0e4e133c3a786ef096219dc48582f112421c72034c0690eb902d6466871c80d31c24041872d036200ac3ac821f044602d403486d711e61c7408483d30e7101a609782c90eaa1764041872d036200b40158759043e088c21884cf0962121c38e851b072e05fc3a5804904ee01a2097c0830e5a06c40168365025e1ce421884a9098e09dc3a5892103261c72097c4a9050204343aa40b58e12020c396836500561d6411e86ef02c60b3404c821d0c9a1d5439c80af88b2241a041c21f04421cf43ae8083038e23143774083815e1d3c39e875d07aa0b0c0168365025e087c099812302520884462819b0dde025c335867b01061cd2015c21f044200ac3ae80b5121a1cb205ac70902ce018405a871d06ba08f4016816302d2058426684e90212042c39c875503da10f20b4c16700c208f40b181ab02121ce20b3c6d7004e0a0c05a871d06ba087c48584dd09661ce42998171086e084a05ac0b5004e241436b40b5816a1ce4111821f0a361d2c13a89050dae1c2402681ab1226086205ac02b0eba088c10f851b120a02d409181290226115c10940b58e9600ac3ae84810252043417887550cee1d3c16e82bf045100ae01582cd0dde0b243aa80b502161b5a05ac02b059a1bbc164875505861d3c0868739087602bc396835d050602d43a589210e3a05c444d87b6816b00ac16686ef05921d54161874f021a1ce414183a5015e1cb405a83d7045a0e2c0c740b5835a1762015c35d045a087c110822300561c7428d874b071609d448286d7004e08c402684f909fe13ec45084c10a1e099c0cb81670dde02d40d981c50e5a1ce40ce834d03e502d6251838b0e2a054c365821502d21cb4057874f07aa026c119888f05be08bc19283f7016a102c403843906e60ce20b4c4e102a60f5c04c8325000a05a4387416789a21c2410f8221043206c428b402b805616e4141827f0dae042c3aa402b8dde00ac118850302ce1cb2015c6ef071a0d7411e822d0e2a1b5c015872d07ae02640d98503115609d413f84bb0e9e085c0a984e109460c940ca8157056624041bb837503de155c07c85588a07140c27f44bb87ae0e341ae822d0e2a) (ReplayFast.packedGroup 6 0x62219cc39b073e04920bdc18702f50cde20e841b025608a410543318776147a099c133100606e440a41c7838e1fda0e1c7fd106a070c4274329895618aa192c673097a1a1218cc1270631085e09e82168157029c055424d8942127c20042238446093413e82830fc50c8e121826a863f0d34135427184e2090e1cc8242844308842088156863b11ac221431b893a117a174c2e90b390afe15f88908633047c088431181e610ba0e9c1450d3507060e081c30fbd072e0e988110395054e3fe8153107506be0d783110b76075c2e2431183ba078c33640ab815602ca03cc15b00f10c363ba82830ef10c1e09e85ca86070c0c3b282750ed10c0e14182770f0d0276054809c82db123c0b68310860318dc31081df0c1d0bf621185a9108e18b217cc61b0a990bde02d826c85eb0b1c32742f18c5e0c0c31142ef845223aa174c4ab0b490b7e23e846085bb16ac18185a0859f19042a58622859b18842a586328407221c15c8202818b17c430a8657018a1922163c6470ca90af64688622856f067c39442b581e2017a021c02100850ace3ce827d0fdd0ac61bd841681af103c06b41e1923e07842a385ca83c3078448e42af86ce0eba156c36106ca10a440b42ab80ae0a5a149c76710d21f02115c367125a0eac227844b04550a362418475083d09ee41f877904b6210a13cc39503f9099e22a836d02ae0eb2101c4330405095e0168256846b113411a41d9893a069a0d7c67d03b2173a0aac155035e1abc40a424f8d4201042e7423588a2044a0f0c23503c109363f387e884471e4c3cb82750f2907860f0868c83ef0604006822302ea07dc06380b284870e7408940dd81ba1352120c7610f46096c3d2423f893a11720e3c837038e1f6a0dfc1bf1009014e029807083b7076c2f985f703be182207bc0f705dd08f60dd81bf102908ee09a819e835f05540e381af106508e63bd825b10b908de1b3890e846b07740f486948467088406580b28463127c183832e817b005405e40fd81fa02ca117c1c7097d00f607880b2805b00b401e422d805a0fc20abc02d02ad0276016809c82bf00b40af41a1805a0682115c02d0d45014e0168052845300b416341ed805a0dfa0d3c02d0d5904de0168722826b00b41f24131805a23e204fc02d013d02a601680a8825700b40f64125805a2292089c02d091102ce0168136813712343444099805a00f412a4047804a12ba016c6cd02620264385813502261d5c18c831b061e1d7c04d8363005a08a437880470007000c059402d886e04d40898757056e14d43a8874107aa00b204cc70b02261d5c04c822d01361d04371810b034d0266089875701360abc0898757056a04c4385813506320494095831b0e820d9411f830f08a6115c0888511045e036c04c80b28137096418c831f0541026604c809b045609d43a9422f8dd21bb413a86f6845b044c1578756834f1b643ad81a58506136209ac1a5026304d4098812502561cd20d2c1130eae06940d3822d0e2606e437a422d834a069c0de81b50e76044c0868756834b121409881d5034a1bc40dd870a834f069c38981bf0dc1069e0dd81bd0df506960898757105a04340d386fd034a1c020ecc1d90d1d08a609a8131024a04ac114422b863a0c6c39582bd0e9108a639a86cd01b61bc210cc3a90d4e172c0f386788227044c10c8319063608a411586c08227044c15b821905e611fc23b831b063e1d44116845b0ebe1b4416086750e9908b615b87510432136c3a082bf0c7908ae36282fd0d7108a6114830105ea1b0a089c2f30256049437f811284531afc17c86b6843308643a6827b0e05086636a8218843b001c373421986360c7c45c86df04321d0c14286d2843309fc14086da8253100c051882d006202f2016c365005a0b0c09442178776058210ac40f083d083e06380e484170da4202403d807a1c5a07dc0fb0866221c15c81fe810b021400e406d80da01bc063416f807e00720b0c30302c103e607c816e800b00141a54209800a0f6207bc00501ed03c600280f0840f00141e140e9800a03a20fec00504f107ce002870c80f3001403c41f1800a232204fc005013d07be00283c083db001446141cd800a22d20e5c00510a9031e00280c6803b001400e4151877605420e4c49b065106ce06484a480ff00140c0800d00fd064e2bf85770ae2234417f857c82b706ac0ad814703260d0c1a883af0aee024c0d9415b83260c34179815b0ae223442bf41b3822e04543fa80ad09b6118a0d8c34306a20eba0adc15b0ae2081c2b4415b82b605640c981fd0add06b60f484aa835700340c0818c832706b42b78585032615c40ad8569035606c401b856c8363075c28441ad82b60564011419382b60564011819283570d540ad834307fd065e0ad8036832b158c2c5813d0ac1064e2b882090add005e09f85c2801b15942bb818b03260d441a183af0a16005c1378343001a092c0074193810e0f1c19840f981f20ac2035c24d0a0e1454146846d00d5064624c84f081bf04ec26280de831f125c444416f881a05ba0c1c41103a905fe1f981e5030505c63e687c910da09f43df416f85560b3a0b6c43f0a410596248808c82a312641e7403988421244220403788220742011c0f303f5006e1b28544801f1f2c007886704fa1ee2007c27505061f0a002c353003608dc00281c9001e)))) (q (q (ReplayFast.packedGroup 6 0x40401d8085003a041c1a387c683e70ecc0f98237052d038602081390a46149426183b501c2046c0cc402d805a1a6209bc18b0bdd048e0918686805300a409b40a9805202a203ec02900f90276014809c836700a40d940f1805203c2033c02900cd039601480e4841700a410541058052041200ec0290039074e01481d2845700a41a041cf8052073a114c0290671087e0148270815700a405542018052090a0ffc029046907b60148256805b00a401641578052055a0d0c0290341056601481ec825700a4095412580520492089c029022502ce01480b2800b00a40ac8401067210740028229030e1c120e5c1bd0fd9066609c8898807b00a40a2803c8017002c0cc81ca83f70a3c12841f580520bba0f8c1e30c41067609c84c51105066e14788ac81df03bc17687250fe9029e3d3827d01b6088a03ec19b03ea0674053807c83cb010c47d41b1873606c2029c02900a5027e014809e810302043de4009801208b20e9c369066d073e1b4834283870e441e4410785ae0b541c0825481532444172834d00b20aec08380a8837f0dbc12f41b78d02078c2e940f191c603c4095409d829e027444541238d7e1adc34e869302461ad2018c0e7037e00c40a68043070e06dc19e82a68063043401881b5037f06dc05d8145008606ac0ba80e8836f010c0c641b581e6028c0fd41b386720d0c14a81b1830e1432081c1bf020607940f185b28133056c24e8383070a0262013c35d004d06a60da815c833f0fec002419388561e7a0afc45b084e10940024025804a2454375408b8772022a06bc1a701ad0276173809c829709240e9408d8a4a046c29e40758272010424a81e90e360232035c07505c201ac25a408b80ea04e40f487f1071e13cc25c84eb0516022a0a1c1ef031904d612e869882530eec2a880770a6d009e01383eb11b503f6453815081ef03dc352813b0bad03de0a1830681eb20e442540f188ea0b7a031c37d04ba018a062c30909c9026e1d880798d9e0aa2036c06d0b7604ec33e406f813611a420c406d827a050c2db4067826a070c089405f8c46019c32040438052052c02f806f0086039a02fc0e7017202ec0c5809100f203140ad806d06d204a4188873107060cdc0d988c70e3221dc08c805e80db031407380910296062c036803101ea0bcc08080f106120a742508019033e06a40ff80ec81eb01b401886c7018a052c08a83c501ea06dc07c40f180da0e1436380c502b601e407380910176052c0828101018e0d04146801904f208fc15087bd061d01b6062807901ce245c04880bb0106057c0e780f1020a01b40668309053a0cac15881b1057e0c8c00740f182b602ec0a581b301e101b6179806c818b01e4073810d018a1cc40a680c501ce01e4398841d0836099c1c18091029609cc44e8341021a081448b82a101ee1db41b48193066e081c148880d015a0b1c15e40f780f203f2062c14b00f209cc048889d0682039c05d81b3021a245c06284e50a9e0a741688471066a0ccc115816901ee09ac056826e818b052c0c58917040a04340488273046603f414985390f5e0d8c0d980bb01b202240c982cf058200040f8816905fe09a406240fd840a0b3203cc0e7122e02ec12c8387094a20ac0d881db0fe60d2a036c1db02660802021c0b900d9000e001804280db01b407e810900f106d615981b50f4d06c60d8821e84d31f14052808304d20a3414b4225844a181a168c7c507c601ec041420b8416111c09242b5856a0bd213ec30304f90ab643c879104b62212075c2ad01d509be35486b30d761ad416886bc80b7016c13741cd82b6073418d42cf8c9e152c313419f8156067a00dc27f0035087e1b38278833f067c42c821e85930bac17b42b385661ed2160c8230f160d644094279875e199413c42bf8c7e1914318864305a218ea13ec7810efa09f43b1423b85ba169210fc21f047503b62fe85fb0bd2180c07685f4856b0b1c182865c80a700bc02942018bee1bcc30241b791ea06da050c0a1040108b600882b4838f104c3e340f181e204520e2c1d5025a0622051c0a3080e08b40cd416382c606320e0c3670cc9057e28984070196057a07cc5f50c0217ec2ff860301f217ca0dfc2bf0c1106de0e082c1036e06fc3e941b7837206dc3eb41c1838e070440081c50fa10b060dd81b5037a1f8215fc10303d216b210fc21f0335083e23583cc83e305140f8820e810b020404240e581ca04160828101016502f600480bc845b0fa447b41e7900a136442d40f985f603e20b4c169045a0b240f3422d857e21d20cec19d10b208b20f3c2c110dd040e331866903ce16ba029c10300a509ce07f811c84a702b41674099839a117200ec02d01660264040801c82ff17ec32285930c7e188c0bf863c83bf184c32981df0c4d09461288253068a09ca186c777061a20ea1aac5ab0c3218ba1a9c62303ba18421a8c62f095619720e1c1f903850d3e2a5859c85571ac42cf405180a20aaa186c25b10810a161868760850316442558594847308e4142828105062142142c7ad04fe1eaa100c8f70402137a11cc83f107a0a143d1416f8472215a02fc05f03fa05ba1a5c83b09b21ff21a4c6cf0761070e1cf8434833f02ac0cf41338266070a036c10902b601b21a1c159066d048609084a686830df412b433f81aa094438f838103a90cf61e38087810e) (q (ReplayFast.packedGroup 6 0xe14095402f83c618ba012c0df0c51008e1c181d28043073c20f401f891e10dc06c802100820304472808f003e12dc292806105fa078c31283b50c1a0664208811b00e603742f580b1078e07540e283190dba00da010c13d0042078c2c880230c55008609e83210042225414080238c460e9c198818b0bd5008631588090ca1007e07088e480371254249862a80270f840248404800f010c0018000800b010c00140018eee000400f824700021ff441d8365003e008c049884d0356249c01284c70996096c45088b310820df400982a3021e001c1448835108a0e2c13a82e31176013c21b884f000a2092009c01f03d620ec0008023004a096c420837d07121ff41b28927099e13f426388a1109a0084425827f003600fc07a82cb109e0f7c3ee81b3083a106c3e3882500260b6c44b8844804b000400f81eb00462134049883b0ffa0d2c13a827f004a0aa4422884b0712203c1958057016a0dec0894025800209d413f88451096015c2c4810b016a1f74092822f109d007e04b8001004a211402b881b0ffa007c426835f04b220ec0a9834b008a09fc0448071109600bc01d4025803e213412c809700f9007e000852f04ba00cc1d840018ffa1ea400f81eb103600d400081c10a4e2094422804b02d606040df883b04ee070441287fd10760d94057806480031ff43d4884d012e20ec3f981a504b21ea400080890ffa213441d825b108202dc012884480031ff43d4884d06be025c3f9800080fb20ec13a834a80f30d7c41f4047808e1052035c2d705a6034c09a402586be0092031c009055100ee05482c4804f192c2d181e90c4900360f181d70b35000e001838705f9000e03c82fd07060e140018411032e0144095400380f2062c035806305fa0e0c1088147011200a424e86cf025e01f4006810d000604640ff840f02aa0c2c07c400d807600340ca802680071b3c0d7820505fa00a4179810f021a23440d1800306ad01ae0318211040a0bf424e86cf074a14bc15783130442055c0d7812f0812125c1e5853f0a8212b427a84d50a8616bc2e685c10b6e17241dd821a80c70bf4014849d0d9e0e0c1c28099083e07341d2841105e606bc27b812e804f0eec013405d818604e4020806a80a3014414e805c80a3017404983b7077e0a4415781a3001e010c07b86410ff6190a001c0eb02ba1e9c13e8223014e0144001405d83161f3c122809300ba0de40e188b1001d01761db80430b42190c311813b032201560f185fa80a717e400ec1f10b3d004e100819a800f07ec031828f000e004c06982a105920cb400e40518376072a01fc3610ab500f601f81a1002a00f4055404980520da4201403d830a05da019c6cf0126058c1524029893a00a4222803d00520ff4388402980660ff41fd80530092014422b8449040a12743678029070e04641b8825280a700cc224849d00790146019849d08920ff41fd88c1007a01260c0800d03dd00fe0c388768067127401987bb085600fc02a817b007900fe019835b0f7610ac0ad803f105a076410381b0807f00cc0798733093a0fec0c9815b07fa050c1054033807e00cc08b815b088e1b3c20d849d02260e1c10382a08067056c1fd83fd093a106c01980430092111c0a181128093056c1c180f08067106c01f849d10521b3c02480bd093a136c10f80ad0065012601f83fd02b6106c05e849d10520fec36782f3088e0c5410f8113040e07bc01981a901d900fe01f815b01260fec1fe849d083606340cf81ef084e08041d1403f845205f201ec12503e900ee24e815e806717ec2d086410c46078c255403189420852015c7f905061ffa013c043025e1fec0d740238126026a004c043028a039c00480530046009c4638114804f010c0738009017602e401e402381ce010c05d80b9028a002407f803b0165002607380bb0172009c3678145008606ac09680cb019a031c011810d02120cbc238818d04260a640fb8009056e080c18f402381ce02ec011836b0495008e07386cf01960514013825900860ec4015812d019206ac05d80c7070e063401880a300460be40ed88348063027c02e817505f20acc1de81e68057039c05d80b90086009c36781ab0802093401583e70a9e00c414c80c5021609ac01e81fd0066061c0e7403d820a00ee03f818c8067010c0d5826b02f207f2013c145004e00ec01e8033085a04740a5833b03d900f601d8145007a10b408e822a807b009c0a6882b00760df41c48369010600f40a2832f08e2010c151828f08ce11cc36787c7119605a411581df01e6048a01ec0270d9e0ec402182a300760a3c056821d1206010c0668053085900ee073802711fe051402182a3065e11d423881ab017202ec042829700761c841d08049007e00f2024c0bb017205343678145008606ac09380cb018e014408a8083056d00ee05d8043035602e40428297028a02940778081018e02ca013c309004e033401d80e2804f039c07280bb0216043401981010d9e051402181ab024220ac0748049020e00c419282a310ae1ecc0f988610506009a083c3ef0802041a080c101028a08aa083c301109d03960a280e7020208ac36780430356048415181f301ce00cc086816f1056042c18486cf01ca003c1d081b505f1039636780430c3a00c40bf40e385b2059c0e3842c8077033402181ab028a038c07280b90176) (ReplayFast.packedGroup 5 0x2c405f800f0086009200ac0f305f1001e0078043000e01b400186050c1605841dd818b0bd1001e00780430006006c00a800707da007c010859d0b4a08ec10688d08043078c31482f1027a05b42358160803f18bc0f185aa802b000c0f283a7005d001e00d800f008600541508053000e06e400881e30c52007c3174007800e025c1568093051e05c200ac01b000e025c007829b056a024c0c58015040a0be40dc80a102e1005600d8003001e010c00a801103c618a200dc007012e003c009801b10a6024c11c82f306a20fd4294401b8006003c1d38350802b23442ce85eb042e18ba008c00f00860d3c02185a4801f0a7c14e80430022005419f800f03c20002007c29f00220ccc14e814f002a00b402d82af012e024c0074015853e004419982af012e062c049829d00860054000800f04c2000c08180270252126400d862c802b0a7c0088333055e025c02080150316024c14e808900421324120827b008e01942f6863b009a05ca010c01100860862008c4a1012e005414f829d008600442d0802b00260064018815906a60c32008c0930002128404b814f053e0a740218519000e00ac009800f00220b94118800300c6008c1aa4015853e005434f8043036e000200ac015000f001c1d8401580420052020c01301d50086010829f00860aac015c411002601ea010c0930112025c142802100d60114015401580020a7c021861e802301a4164826d04ca01640598011002a0122012c00305d2063c01240398082019a015c7a1103a0a0c40c4023874e0ec4439402180561e62009c0010026012c17e401380260e1c15180210319004e20d804b06d2004c0e8802300720002011c38700a2008a010c3830836107419e83c7004101ae1b2807880cf050426a808d01b9018e0288091026e010c31380670baa17842ed815100ee14fc25684eb039214ec2ef80630bb9019e09b86270276019c35583bb0322078c34140678006189c09d8091026e05441dd80fd0a7e064410284eb03c607740ad868b0c7a014409b82a10942018c03b853b04c61a5c3648385070608240d340638942103c035809d0225015e033833c807315c42b681dd0abd000e001804b0b4d000e01c865b0006197c0d6862a800700e432d832900720e1c32d863501b2000c330801f0c0d00e631586cf0cc2194401c820d0c0d00e63678661092204ec11384ef09da1524296805700c6197c25080c50cb200e41fa860680c707a403740578d9e19841828642809f08342a5404b809620ac1c381db0001012e021806280170054005404981ae044a01fc3a7060a0c742a9403b8082059408d819c806b04fc07e40338822))) (q (ReplayFast.packedGroup 4 0xe2fb8005000e0a642fe80070012001401680030bf6166404583870c1100160078007001618242508003093200b43678005001216fc01886670292139c338841101a2006c0ea8037067a0f1c067804903f200f2002c5ff000a001c00586090012003c250802d00061b3c09f85fb007e081417c859900761ec406a84110c0200bc01b805d0bfa0f1c02b400f805a000c00386cf027e1a1434086830c7200fa005c5f9005a001c03a80090b31001e2ff802d0066181400382050e5e17da003c5f70c0a00cc001802d064e14ac27a84970e5e005c02086090052012c00a82f90b321ec420881d5001e047c003811101620e1c01c85f8800f002c2cc860b0c0a00cc001802d064e14842828141004201843838317044a17ec06d8287000e0b0c3f540418096108a019c60505fe17ea018c181000900be18480fa805300a401780988047093c011401f8706007a017c349004307041b387110042021c002401f803e00ca002c005031900b6002858e804f00142c64025800a1642011c0050b2d008600282a4803f00140d5401b800a0a8a008c2fd0001003e06a82b9006d001e107816c800b000400280430036001c2cc85ab041a0042003c00f0036001c02a401b800e188a007c01b000e003c32082c700bd006e04a80910126081417c88d70262) (q (ReplayFast.packedGroup 2 0x42000c0110002000c00e8007001a0012003c38700260a3400c801f030600dc01581a7025a122c0018009000e062436e813280130024000823d03c600e401240098002078c011876f037a1e3a003c0070bc6174402785e6800f009c00385e50b9e16c41068034800f009c1ed85b5009e16ba002c85f0b39) (ReplayFast.packedGroup 0 0x258001070e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12781 : (runProg 6 (evenMask 217) (s12781,get4 s12781 0) p12781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s12781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7237 u82 82) u92 92),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1497,(R (R Z3014 u90 90) u106 106),(R (R (R Z5334 u22 22) u86 86) u90 90)⟩,⟨⟨(R u79 Z341 79),(R (R Z7789 u44 44) u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1942,(R u127 Z3256 127),(R (R Z5542 u90 90) u102 102)⟩,⟨(R u78 Z704 78),Z2360,Z3661,(R Z6192 u82 82)⟩,⟨Z1129,(R u113 Z2634 113),(R (R Z4300 u22 22) u86 86),(R Z6846 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7365 u44 44) u83 83) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3127 63),(R (R (R Z5363 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z437 65),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R u127 Z3296 127),(R Z5713 u96 96)⟩,⟨(R u79 Z744 79),Z2454,Z3759,Z6346⟩,⟨(R Z1286 u90 90),(R u113 Z2745 113),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z6920 u83 83) u92 92)⟩⟩,⟨⟨⟨Z159,(R (R (R Z7655 u44 44) u92 92) u108 108),Z159,Z159⟩,Z1736,Z3200,(R (R (R Z5386 u22 22) u86 86) u102 102)⟩,⟨(R u15 Z518 15),Z2142,Z3420,(R Z5807 u102 102)⟩,⟨(R u15 Z767 15),(R u113 Z2528 113),Z3832,(R (R Z6552 u44 44) u108 108)⟩,⟨Z1305,(R u127 Z2847 127),(R Z4980 u96 96),(R (R Z7004 u44 44) u108 108)⟩⟩,⟨⟨⟨Z247,(R (R Z7725 u44 44) u108 108),Z247,Z247⟩,Z1871,Z3227,(R (R (R Z5416 u22 22) u86 86) u120 120)⟩,⟨(R Z590 u44 44),Z2318,Z3553,(R Z6104 u82 82)⟩,⟨(R Z889 u22 22),(R u49 Z2549 49),(R Z4078 u96 96),(R (R Z6719 u68 68) u92 92)⟩,⟨Z1404,(R u113 Z2947 113),(R (R Z5039 u106 106) u120 120),Z7127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1504,Z3018,(R (R (R Z5338 u22 22) u86 86) u90 90)⟩,⟨⟨Z353,Z7813,Z353,Z353⟩,Z1977,(R u127 Z3263 127),(R (R Z5558 u90 90) u102 102)⟩,⟨(R u78 Z714 78),(R u78 Z2378 78),Z3682,(R (R (R Z6214 u44 44) u82 82) u108 108)⟩,⟨(R Z1181 u83 83),(R (R u116 Z2694 116) u120 120),(R (R Z4395 u90 90) u106 106),(R (R (R Z6869 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1631 u24 24),(R u127 Z3153 127),(R (R (R Z5369 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z447 65),(R (R u104 (R Z2082 u102 102) 104) u120 120),Z3324,(R (R Z5754 u102 102) u106 106)⟩,⟨(R u79 Z749 79),(R (R Z2479 u40 40) u44 44),Z3763,Z6418⟩,⟨Z1292,(R Z2778 u22 22),(R (R Z4950 u22 22) u86 86),(R (R (R Z6977 u44 44) u92 92) u108 108)⟩⟩,⟨⟨⟨Z194,(R (R (R Z7673 u44 44) u92 92) u108 108),Z194,Z194⟩,(R Z1761 u102 102),Z3210,(R (R Z5393 u22 22) u86 86)⟩,⟨(R u79 Z543 79),Z2153,Z3489,(R Z5838 u106 106)⟩,⟨(R u79 (R u78 Z788 78) 79),(R u113 Z2532 113),Z3860,Z6608⟩,⟨Z1341,(R Z2855 u120 120),(R Z4991 u96 96),Z7015⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z7744,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1912,(R u63 Z3237 63),(R Z5462 u96 96)⟩,⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z2329,Z3602,Z6132⟩,⟨Z937,(R u116 (R u113 Z2569 113) 116),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z6729 u68 68)⟩,⟨Z1413,(R u113 Z2956 113),(R (R (R Z5313 u22 22) u86 86) u90 90),Z7150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7270 u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u78 Z1536 78),(R u127 Z3051 127),(R (R (R Z5343 u22 22) u86 86) u102 102)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z7836 u44 44) u108 108),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u104 Z2006 104),(R u63 Z3268 63),(R (R Z5605 u96 96) u120 120)⟩,⟨(R u78 Z718 78),(R u63 (R u15 Z2411 15) 63),Z3701,(R Z6230 u82 82)⟩,⟨Z1236,(R u113 Z2727 113),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z6883 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7600 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3164 127),(R (R (R Z5373 u22 22) u86 86) u102 102)⟩,⟨Z459,Z2107,Z3378,Z5788⟩,⟨(R u79 Z753 79),(R u49 Z2509 49),Z3813,Z6442⟩,⟨Z1297,(R (R (R Z2803 u86 86) u102 102) u120 120),Z4962,Z6984⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7683 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1812,Z3219,(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120)⟩,⟨(R u79 Z555 79),(R Z2214 u44 44),Z3496,(R Z6034 u82 82)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2536 113),Z3868,(R (R Z6656 u44 44) u108 108)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z5009 u96 96) u120 120),(R (R Z7041 u82 82) u92 92)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z7759 u44 44) u108 108),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R Z1922 u102 102),(R u127 Z3248 127),(R Z5520 u90 90)⟩,⟨(R u79 (R u78 Z646 78) 79),Z2345,Z3617,(R (R Z6152 u44 44) u108 108)⟩,⟨(R Z1046 u22 22),(R u113 Z2575 113),(R (R (R Z4270 u22 22) u86 86) u96 96),(R (R (R (R Z6774 u44 44) u68 68) u83 83) u108 108)⟩,⟨Z1470,Z2978,(R (R Z5323 u22 22) u86 86),(R Z7216 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7333 u83 83) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u63 (R u15 Z1569 15) 63),(R Z3094 u44 44),(R (R Z5351 u22 22) u86 86)⟩,⟨(R u1 Z414 1),(R u104 Z2061 104),(R u63 Z3273 63),(R Z5653 u96 96)⟩,⟨(R u78 Z723 78),(R u127 (R u79 Z2437 79) 127),Z3719,Z6310⟩,⟨Z1273,(R u113 Z2738 113),(R (R (R Z4938 u22 22) u86 86) u90 90),(R (R Z6905 u82 82) u92 92)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7644 u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3188,(R (R Z5381 u22 22) u86 86)⟩,⟨(R u78 Z486 78),(R Z2133 u106 106),Z3397,(R (R Z5798 u102 102) u106 106)⟩,⟨(R u15 Z763 15),(R u49 Z2524 49),Z3828,(R (R Z6514 u44 44) u108 108)⟩,⟨Z1301,(R u63 Z2814 63),(R (R Z4970 u90 90) u102 102),(R (R Z6996 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7695,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1818,Z3223,(R (R (R Z5409 u22 22) u86 86) u120 120)⟩,⟨Z565,(R Z2240 u108 108),Z3517,(R (R Z6084 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2541,Z3882,(R (R Z6682 u44 44) u108 108)⟩,⟨Z1397,(R u49 Z2932 49),(R Z5027 u102 102),(R (R Z7102 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z7768,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1932,(R u127 Z3252 127),(R (R (R Z5533 u90 90) u96 96) u102 102)⟩,⟨(R u79 Z659 79),Z2351,Z3632,Z6166⟩,⟨(R Z1071 u86 86),(R u116 (R u113 Z2621 113) 116),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R Z6827 u68 68) u92 92)⟩,⟨Z1491,Z2990,(R (R (R Z5330 u22 22) u86 86) u90 90),(R (R Z7228 u82 82) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1499,(R (R Z3015 u90 90) u106 106),(R (R (R Z5335 u22 22) u86 86) u90 90)⟩,⟨⟨(R u79 Z343 79),(R (R Z7790 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1943,(R u127 Z3257 127),(R (R Z5544 u90 90) u106 106)⟩,⟨(R u78 Z708 78),Z2362,Z3665,(R Z6194 u82 82)⟩,⟨(R Z1153 u24 24),(R u116 (R u84 Z2682 84) 116),(R (R (R Z4304 u22 22) u86 86) u120 120),(R (R (R Z6851 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z7388 u44 44) u83 83) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3140 63),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102)⟩,⟨(R u65 Z440 65),(R (R u104 (R Z2079 u102 102) 104) u120 120),Z3317,(R Z5716 u96 96)⟩,⟨(R u79 Z745 79),(R (R Z2475 u40 40) u44 44),Z3760,(R Z6404 u92 92)⟩,⟨Z1287,Z2750,(R (R Z4944 u22 22) u86 86),(R Z6972 u92 92)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7658 u92 92),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1737,Z3201,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120)⟩,⟨(R u15 Z519 15),Z2144,Z3434,(R Z5810 u102 102)⟩,⟨(R u15 Z768 15),(R u113 Z2529 113),Z3847,Z6564⟩,⟨Z1306,(R u127 Z2849 127),(R Z4982 u102 102),(R (R Z7011 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z7726 u44 44) u108 108),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1873,Z3228,(R (R Z5420 u90 90) u96 96)⟩,⟨(R (R Z612 u68 68) u92 92),Z2319,Z3575,Z6110⟩,⟨Z934,(R u49 Z2550 49),Z4106,(R Z6721 u68 68)⟩,⟨Z1406,(R u113 Z2952 113),(R Z5051 u120 120),Z7129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7255 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1507,(R u63 Z3024 63),(R (R (R Z5339 u22 22) u86 86) u90 90)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z7817,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R Z2001 u40 40),Z3264,(R (R Z5559 u90 90) u106 106)⟩,⟨(R u78 Z715 78),(R u78 Z2384 78),Z3683,(R (R (R Z6216 u44 44) u82 82) u108 108)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u49 Z2706 49),(R Z4538 u96 96),(R (R (R Z6874 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7577 u92 92),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1659,(R u127 Z3154 127),(R (R (R (R Z5370 u22 22) u86 86) u96 96) u120 120)⟩,⟨(R u65 Z449 65),Z2084,Z3326,(R (R Z5771 u106 106) u120 120)⟩,⟨(R u79 Z750 79),(R u104 Z2494 104),Z3764,Z6420⟩,⟨Z1293,(R (R Z2800 u102 102) u120 120),(R (R Z4951 u22 22) u86 86),(R Z6978 u92 92)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7678 u44 44) u92 92) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1763 u102 102) u106 106),Z3212,(R (R Z5395 u22 22) u86 86)⟩,⟨(R u79 Z544 79),Z2154,Z3491,(R (R Z5935 u44 44) u108 108)⟩,⟨(R u79 Z789 79),(R u113 Z2533 113),Z3861,(R (R Z6610 u44 44) u108 108)⟩,⟨Z1343,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z5003 u96 96) u102 102),(R (R Z7029 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z273 u14 14) u22 22),Z7746,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,(R Z1918 u102 102),(R u63 Z3238 63),(R (R Z5514 u90 90) u106 106)⟩,⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z2330,Z3613,Z6138⟩,⟨(R Z940 u20 20),(R u116 (R u113 Z2570 113) 116),(R (R (R Z4259 u22 22) u86 86) u90 90),(R (R (R Z6743 u44 44) u68 68) u108 108)⟩,⟨Z1447,(R u113 Z2958 113),(R (R (R Z5316 u22 22) u86 86) u96 96),Z7161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1548 u86 86) u90 90) u96 96),(R u127 Z3056 127),(R (R (R Z5345 u22 22) u86 86) u106 106)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z7845 u44 44) u108 108),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u104 Z2007 104),(R u63 Z3269 63),(R (R Z5618 u102 102) u106 106)⟩,⟨(R u78 Z719 78),(R u63 (R u15 Z2417 15) 63),Z3703,(R Z6232 u82 82)⟩,⟨Z1248,(R u113 Z2731 113),(R (R (R Z4790 u22 22) u86 86) u102 102),Z6891⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7626 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3166 127),(R (R Z5378 u22 22) u86 86)⟩,⟨(R Z480 u14 14),Z2108,Z3380,(R (R Z5789 u102 102) u106 106)⟩,⟨(R u79 Z754 79),(R u49 Z2510 49),Z3817,(R Z6452 u92 92)⟩,⟨Z1298,(R (R Z2804 u86 86) u102 102),Z4964,(R (R Z6987 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7687 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1813,Z3220,(R (R (R Z5401 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z556 79),(R Z2236 u108 108),Z3498,Z6064⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2537 113),Z3874,Z6668⟩,⟨(R Z1390 u92 92),Z2912,(R Z5012 u102 102),(R Z7042 u82 82)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7761 u44 44) u108 108),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1929,(R u127 Z3249 127),(R Z5522 u90 90)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2348,Z3618,Z6154⟩,⟨(R Z1048 u22 22),(R u49 Z2607 49),(R (R (R Z4272 u22 22) u86 86) u96 96),(R (R (R Z6813 u44 44) u68 68) u108 108)⟩,⟨Z1478,Z2981,(R (R (R Z5327 u22 22) u86 86) u90 90),(R (R (R Z7222 u44 44) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z7338 u44 44) u83 83) u92 92) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u116 Z3099 116),(R (R (R Z5352 u22 22) u86 86) u96 96)⟩,⟨(R u1 Z415 1),(R u104 Z2063 104),(R u63 Z3274 63),Z5671⟩,⟨(R u15 Z735 15),(R u127 (R u79 Z2443 79) 127),Z3722,Z6326⟩,⟨(R Z1282 u90 90),(R u113 Z2739 113),(R (R Z4939 u22 22) u86 86),(R Z6907 u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7647 u44 44) u92 92) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3195,(R (R (R Z5382 u22 22) u86 86) u102 102)⟩,⟨(R u78 Z496 78),(R Z2134 u106 106),Z3412,(R (R (R Z5799 u102 102) u106 106) u120 120)⟩,⟨(R u15 Z764 15),(R u113 Z2525 113),Z3829,Z6532⟩,⟨Z1302,(R u63 Z2815 63),(R Z4975 u90 90),Z6997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7696,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1822,Z3224,(R (R (R Z5412 u22 22) u86 86) u120 120)⟩,⟨Z579,Z2295,Z3519,Z6096⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2546 49),Z3885,(R (R Z6684 u44 44) u108 108)⟩,⟨Z1398,(R u113 Z2940 113),(R Z5029 u106 106),(R Z7107 u92 92)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z7771 u44 44) u108 108),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1933,(R u127 Z3253 127),(R (R (R Z5535 u90 90) u96 96) u106 106)⟩,⟨(R u79 Z660 79),Z2353,Z3637,Z6168⟩,⟨(R Z1072 u86 86),(R u116 (R u113 Z2622 113) 116),(R (R Z4284 u22 22) u86 86),(R (R (R Z6834 u44 44) u68 68) u108 108)⟩,⟨Z1494,Z2992,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R (R Z7229 u82 82) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7247 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1500,(R (R Z3016 u90 90) u106 106),(R (R (R Z5336 u22 22) u86 86) u90 90)⟩,⟨⟨(R u79 Z344 79),Z7796,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1944,(R u127 Z3258 127),(R Z5550 u90 90)⟩,⟨(R u78 Z710 78),Z2365,Z3672,(R Z6202 u82 82)⟩,⟨(R u88 Z1158 88),(R u116 (R u84 Z2688 84) 116),(R (R Z4310 u22 22) u86 86),(R (R (R Z6858 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1629,(R u127 Z3151 127),(R (R (R Z5365 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z441 65),(R (R u104 (R Z2080 u102 102) 104) u120 120),Z3318,(R (R Z5721 u96 96) u102 102)⟩,⟨(R u79 Z746 79),(R Z2477 u44 44),Z3761,Z6408⟩,⟨Z1289,Z2753,(R (R Z4948 u22 22) u86 86),(R Z6973 u92 92)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z7662 u44 44) u92 92) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1759 u102 102) u106 106),Z3208,(R (R (R Z5388 u22 22) u86 86) u102 102)⟩,⟨(R u15 Z531 15),Z2145,Z3437,(R Z5813 u102 102)⟩,⟨(R u79 (R u78 Z785 78) 79),(R u113 Z2530 113),Z3848,Z6566⟩,⟨Z1307,(R u127 Z2850 127),Z4987,Z7012⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z7736 u44 44) u108 108),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1894,Z3229,(R (R Z5424 u90 90) u106 106)⟩,⟨(R (R Z613 u68 68) u108 108),Z2326,Z3591,Z6118⟩,⟨Z935,(R u49 Z2551 49),(R (R Z4254 u22 22) u86 86),(R Z6723 u68 68)⟩,⟨Z1407,(R u113 Z2953 113),Z5053,(R (R Z7132 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7256 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1513,(R u63 Z3037 63),(R (R (R Z5341 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z7833 u44 44) u108 108),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R Z2002 u40 40),(R u63 Z3265 63),(R (R Z5599 u96 96) u102 102)⟩,⟨(R u78 Z716 78),(R u78 Z2390 78),Z3686,(R Z6218 u82 82)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R u49 Z2707 49),(R (R Z4735 u22 22) u86 86),(R (R (R Z6876 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7587,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3162 127),(R (R (R Z5371 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z450 65),Z2090,Z3352,(R Z5772 u106 106)⟩,⟨(R u79 Z751 79),(R u104 Z2495 104),Z3765,(R (R Z6430 u44 44) u108 108)⟩,⟨Z1295,(R (R Z2801 u86 86) u120 120),(R Z4952 u90 90),(R Z6980 u92 92)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7680 u44 44) u92 92) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1770,Z3213,(R (R (R Z5398 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z545 79),Z2156,Z3493,(R (R (R Z6012 u44 44) u68 68) u108 108)⟩,⟨(R u79 Z791 79),(R u113 Z2534 113),Z3864,(R (R Z6612 u44 44) u108 108)⟩,⟨Z1364,(R (R Z2883 u24 24) u40 40),(R Z5007 u96 96),Z7032⟩⟩,⟨⟨⟨(R u78 Z275 78),Z7747,(R u78 Z275 78),(R u78 Z275 78)⟩,(R Z1919 u102 102),(R u63 Z3241 63),(R Z5517 u90 90)⟩,⟨(R u15 Z634 15),Z2339,Z3615,Z6140⟩,⟨(R Z941 u20 20),(R u113 Z2572 113),(R (R Z4262 u22 22) u86 86),(R (R (R Z6752 u68 68) u82 82) u92 92)⟩,⟨Z1452,Z2965,(R (R (R Z5318 u22 22) u86 86) u102 102),(R (R Z7166 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1553,(R u127 Z3063 127),(R (R Z5348 u22 22) u86 86)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z7848 u44 44) u108 108),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u104 Z2009 104),(R u63 Z3271 63),(R Z5623 u102 102)⟩,⟨(R u78 Z721 78),(R u63 (R u15 Z2420 15) 63),Z3716,(R (R (R Z6274 u44 44) u83 83) u108 108)⟩,⟨Z1259,(R u113 Z2732 113),(R (R Z4795 u22 22) u86 86),Z6893⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7638 u44 44) u92 92) u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u113 (R u65 Z1695 65) 113),Z3175,(R (R (R Z5379 u22 22) u86 86) u120 120)⟩,⟨Z483,(R Z2130 u106 106),Z3392,(R (R Z5796 u102 102) u106 106)⟩,⟨(R u79 Z755 79),(R u49 Z2514 49),Z3823,(R (R (R Z6474 u44 44) u92 92) u108 108)⟩,⟨Z1299,(R (R (R Z2805 u86 86) u102 102) u120 120),Z4965,Z6990⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7689,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1814,Z3221,(R (R (R Z5402 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z557 79),(R Z2237 u108 108),Z3500,Z6078⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2538 113),Z3875,(R (R Z6674 u44 44) u108 108)⟩,⟨(R (R Z1392 u83 83) u92 92),(R u49 Z2920 49),(R Z5014 u106 106),(R (R (R Z7048 u44 44) u82 82) u108 108)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z7762 u44 44) u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1930,(R u127 Z3250 127),(R (R Z5525 u90 90) u106 106)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2349,Z3619,Z6162⟩,⟨Z1063,(R u49 Z2609 49),(R (R Z4276 u22 22) u86 86),(R (R Z6819 u68 68) u92 92)⟩,⟨Z1479,Z2984,(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z7226 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7341 u83 83) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u116 Z3108 116),(R (R (R Z5354 u22 22) u86 86) u102 102)⟩,⟨(R u1 Z426 1),(R u104 Z2065 104),(R u127 Z3291 127),(R (R Z5673 u102 102) u106 106)⟩,⟨(R u79 Z742 79),(R u127 (R u79 Z2446 79) 127),Z3735,(R (R Z6330 u44 44) u108 108)⟩,⟨(R Z1283 u90 90),(R u113 Z2743 113),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z6909 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7648 u92 92),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1712,Z3197,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106)⟩,⟨(R (R Z509 u90 90) u106 106),Z2135,Z3417,(R (R Z5800 u102 102) u106 106)⟩,⟨(R u15 Z765 15),(R u113 Z2526 113),Z3830,Z6546⟩,⟨Z1303,(R u63 Z2826 63),(R (R Z4976 u90 90) u120 120),Z6999⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7700 u44 44) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u116 (R u104 Z1850 104) 116),Z3225,(R (R Z5414 u22 22) u86 86)⟩,⟨(R Z587 u44 44),Z2300,Z3524,Z6098⟩,⟨(R (R Z886 u20 20) u22 22),(R u49 Z2547 49),(R (R Z3988 u22 22) u86 86),(R (R Z6686 u44 44) u108 108)⟩,⟨Z1400,(R u113 Z2943 113),(R Z5036 u106 106),(R (R (R Z7113 u44 44) u92 92) u108 108)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z7782 u44 44) u108 108),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1934,(R u127 Z3254 127),(R (R Z5538 u90 90) u96 96)⟩,⟨(R u78 Z702 78),Z2354,Z3639,(R Z6184 u82 82)⟩,⟨(R Z1074 u86 86),(R u116 (R u113 Z2623 113) 116),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z6840 u68 68)⟩,⟨Z1495,Z3002,(R (R (R Z5332 u22 22) u86 86) u90 90),(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7249 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1501,(R (R Z3017 u90 90) u106 106),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120)⟩,⟨⟨(R u79 Z346 79),(R (R Z7810 u44 44) u108 108),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1950 u40 40),(R u127 Z3262 127),(R (R (R Z5552 u90 90) u102 102) u106 106)⟩,⟨(R u78 Z712 78),Z2377,Z3680,(R Z6210 u82 82)⟩,⟨(R u88 Z1159 88),(R u116 (R u84 Z2693 84) 116),(R (R Z4312 u22 22) u86 86),(R Z6861 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7567 u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1630 u24 24),(R u127 Z3152 127),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106)⟩,⟨(R u65 Z446 65),(R (R u104 Z2081 104) u120 120),Z3322,(R (R Z5723 u96 96) u102 102)⟩,⟨(R u79 Z747 79),(R Z2478 u40 40),Z3762,Z6410⟩,⟨Z1290,Z2767,(R (R (R Z4949 u22 22) u86 86) u120 120),(R Z6974 u92 92)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z7665 u92 92),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R Z1760 u102 102) u106 106),Z3209,(R (R (R Z5389 u22 22) u86 86) u102 102)⟩,⟨(R u79 Z539 79),Z2146,Z3488,(R Z5816 u102 102)⟩,⟨(R u79 (R u78 Z786 78) 79),(R u113 Z2531 113),Z3854,(R (R Z6582 u44 44) u108 108)⟩,⟨Z1308,(R u127 Z2852 127),(R Z4988 u120 120),Z7014⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z7743 u44 44) u108 108),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,Z1896,(R u63 Z3234 63),(R Z5430 u90 90)⟩,⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z2327,Z3593,Z6130⟩,⟨Z936,(R u116 (R u113 Z2568 113) 116),(R (R Z4256 u22 22) u86 86),(R (R (R Z6726 u44 44) u68 68) u108 108)⟩,⟨Z1410,(R u113 Z2955 113),(R Z5055 u120 120),Z7135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1525 u14 14) u22 22),(R u127 Z3050 127),(R (R Z5342 u22 22) u86 86)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7835 u44 44) u108 108),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u104 Z2004 104),(R u63 Z3267 63),(R Z5604 u96 96)⟩,⟨(R u78 Z717 78),(R (R Z2395 u102 102) u106 106),Z3697,(R Z6226 u82 82)⟩,⟨Z1235,(R u49 Z2719 49),(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R (R Z6877 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7592 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3163 127),(R (R (R Z5372 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z452 65),Z2096,Z3375,(R Z5773 u106 106)⟩,⟨(R u79 Z752 79),(R Z2503 u108 108),Z3810,Z6434⟩,⟨Z1296,(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z4955 u96 96),Z6982⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1783,Z3218,(R (R (R Z5399 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z550 79),(R Z2212 u44 44),Z3495,Z6030⟩,⟨(R u79 Z793 79),(R u113 Z2535 113),Z3866,(R (R Z6654 u44 44) u108 108)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z5008 u96 96),Z7036⟩⟩,⟨⟨⟨(R u78 Z284 78),(R (R Z7754 u44 44) u108 108),(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1920 u102 102),(R u63 Z3247 63),(R (R Z5518 u90 90) u120 120)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2344,Z3616,(R (R Z6150 u44 44) u108 108)⟩,⟨Z1038,(R u113 Z2573 113),(R (R Z4266 u22 22) u86 86),(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108)⟩,⟨Z1465,Z2977,(R (R (R Z5320 u22 22) u86 86) u106 106),(R (R Z7215 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7292 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3068,(R (R Z5350 u22 22) u86 86)⟩,⟨Z406,Z2029,(R u63 Z3272 63),(R Z5632 u106 106)⟩,⟨(R u78 Z722 78),(R u63 (R u15 Z2421 15) 63),Z3718,Z6298⟩,⟨Z1260,(R u113 Z2733 113),(R Z4855 u96 96),Z6899⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7642 u92 92),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3177,(R (R Z5380 u22 22) u86 86)⟩,⟨(R Z484 u14 14),(R Z2131 u106 106),Z3395,(R (R Z5797 u102 102) u106 106)⟩,⟨(R u79 Z757 79),(R u49 Z2518 49),Z3826,(R (R (R Z6476 u44 44) u92 92) u108 108)⟩,⟨Z1300,Z2806,(R (R Z4968 u90 90) u96 96),Z6993⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7692 u44 44) u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1815,Z3222,(R (R Z5404 u22 22) u86 86)⟩,⟨Z562,(R Z2238 u108 108),Z3505,(R (R Z6082 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2540 113),Z3881,(R (R Z6676 u44 44) u108 108)⟩,⟨Z1395,(R u49 Z2921 49),(R Z5025 u102 102),(R Z7052 u82 82)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z7764,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1931,(R u127 Z3251 127),(R (R Z5532 u90 90) u96 96)⟩,⟨(R u79 Z657 79),Z2350,Z3620,Z6164⟩,⟨(R Z1070 u86 86),(R u49 Z2610 49),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R (R (R Z6824 u44 44) u68 68) u92 92) u108 108)⟩,⟨Z1481,Z2989,(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),(R (R Z7227 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7357 u44 44) u83 83) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z3120 u92 92) u108 108),(R (R Z5362 u22 22) u86 86)⟩,⟨(R u65 Z434 65),(R u104 Z2074 104),(R u127 Z3293 127),(R (R Z5708 u96 96) u102 102)⟩,⟨(R u79 Z743 79),(R u127 (R u79 Z2447 79) 127),Z3756,Z6334⟩,⟨(R Z1285 u90 90),(R u113 Z2744 113),(R (R Z4942 u22 22) u86 86),(R Z6915 u82 82)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z7650 u92 92),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,Z1735,Z3198,(R (R (R Z5384 u22 22) u86 86) u102 102)⟩,⟨Z512,Z2141,Z3418,(R (R Z5801 u102 102) u106 106)⟩,⟨(R u15 Z766 15),(R u113 Z2527 113),Z3831,(R (R Z6550 u44 44) u108 108)⟩,⟨Z1304,(R u127 Z2846 127),(R Z4978 u90 90),Z7000⟩⟩,⟨⟨⟨Z244,Z7710,Z244,Z244⟩,(R u116 (R u104 Z1856 104) 116),Z3226,(R (R (R Z5415 u22 22) u86 86) u120 120)⟩,⟨(R Z588 u44 44),Z2312,Z3542,(R Z6102 u82 82)⟩,⟨(R (R Z887 u20 20) u22 22),(R u49 Z2548 49),(R (R Z4058 u22 22) u86 86),(R (R Z6688 u44 44) u108 108)⟩,⟨Z1401,(R u113 Z2946 113),(R Z5038 u106 106),(R Z7117 u92 92)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z7787 u44 44) u108 108),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1941,(R u127 Z3255 127),(R (R (R Z5539 u90 90) u96 96) u120 120)⟩,⟨(R u78 Z703 78),Z2359,Z3641,(R Z6190 u82 82)⟩,⟨Z1075,(R u113 Z2632 113),(R (R Z4298 u22 22) u86 86),(R (R (R Z6843 u44 44) u68 68) u108 108)⟩,⟨Z1496,(R Z3013 u90 90),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R (R Z7236 u82 82) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12781 ok12781)
