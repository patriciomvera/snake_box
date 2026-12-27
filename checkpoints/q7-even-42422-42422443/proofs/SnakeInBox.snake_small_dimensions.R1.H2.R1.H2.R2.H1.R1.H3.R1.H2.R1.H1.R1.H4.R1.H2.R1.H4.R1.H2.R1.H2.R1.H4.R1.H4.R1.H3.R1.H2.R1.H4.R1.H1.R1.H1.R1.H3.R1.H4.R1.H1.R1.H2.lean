import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 1044936275868319800) (lf 57349)) (node (lf 1564833) (lf 878300895061114926) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 14093639762) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143287027277828) (lf 3522875) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3154468875) (lf 963883583041880142) (lf 3154468875) (lf 3154468875)) (node (lf 8634004080183119200394) (lf 9298077846437966217268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 1044909887320522760) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 9298122862643030704144) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711868569) (lf 122608834625599) (lf 16711868569) (lf 16711868569)) (node (lf 8121147507) (lf 909808495837659156) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094462613) (lf 878300893584719896) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 9150368772665060474908) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 1099000915765919782) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227553884) (lf 801732000385220646) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1335431) (lf 3408153) (lf 115455969345604) (lf 1335431)) (node (lf 4362346521) (lf 927848737702264884) (lf 4362346521) (lf 4362346521)) (node (lf 56630151028807) (lf 136352864600136) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044872) (lf 134155384815724) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1663115) (lf 3211591) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1117015865977405536) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 8265042170506912530496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541480) (lf 945830695786921992) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496403) (lf 3449251) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622757) (lf 100065759117336) (lf 12416622757) (lf 12416622757)) (node (lf 50033349713947) (lf 1099000913752653832) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621122665) (lf 9002758795676143108132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107144219) (lf 13087506460) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957843482) (lf 9298059818845317169180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585337444088922144) (lf 1004413779524010034) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 1098969576329019430) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 134153975529546) (lf 10000343173)) (node (lf 303139) (lf 878307492936286266) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 136353804124246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 7305649318299359805448) (lf 7315742795) (lf 7315742795))) (node (node (lf 112160656195722) (lf 3227987) (lf 112160656195722) (lf 112160656195722)) (node (lf 16174817425) (lf 7895909104260166680592) (lf 16174817425) (lf 16174817425)) (node (lf 14430134419) (lf 8265060189303468556360) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 6567788569145960087572) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345173) (lf 3539327) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669491) (lf 9297969744653746339864) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 990896931314827284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 8560118002699601379364) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129237069845) (lf 13087653934) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980074653) (lf 131953073193006) (lf 16980074653) (lf 16980074653)) (node (lf 1925351) (lf 12819300408) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 828760195219259442) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682161262724) (lf 1135014321366990912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829174317131) (lf 9297996778346138517550) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194637) (lf 7305712368694143107080) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706443) (lf 3408225) (lf 13892706443) (lf 13892706443)) (node (lf 100617462112403) (lf 7527082309176361648144) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672326) (lf 8855446073854818779212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641320629) (lf 8560117993903508357140) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429659287) (lf 878301992559493136) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136309) (lf 9298239960631389061144) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 1004418176631062564) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 8117477209723059650596) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286293) (lf 13691805772) (lf 1286293) (lf 1286293)) (node (lf 1581247) (lf 109963377180726) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 12818677828) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 909828284765208632) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 13288128580) (lf 90119)) (node (lf 1564827) (lf 900827139535339566) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 15570108511) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649227) (lf 1117005970372755534) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688581) (lf 9298122882434240004148) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 108860778528776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3457393) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 85772107743256) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040009) (lf 1004392885984198664) (lf 2040009) (lf 2040009)) (node (lf 7986667575) (lf 134150351650836) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 900827138058944536) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280857) (lf 8855247889082935050268) (lf 136901614280857) (lf 136901614280857)) (node (lf 778331) (lf 105014769516586) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 828753598149492774) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1597579) (lf 3522841) (lf 1099005860212703300) (lf 1597579)) (node (lf 6510092321) (lf 1080971125033140276) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 119860458373196) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 666607516205088776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3424585) (lf 13624369291) (lf 13624369291)) (node (lf 11745452199) (lf 1135043458626453624) (lf 11745452199) (lf 11745452199)) (node (lf 999912930287337614) (lf 8043708263219759530048) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1098953083654602760) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148056213) (lf 112160387203096) (lf 12148056213) (lf 12148056213)) (node (lf 104576584825608357357895706) (lf 860280997248581652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 93469494558756) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107389979) (lf 878304192388087836) (lf 6107389979) (lf 6107389979)) (node (lf 12550758555) (lf 9298122869240100470812) (lf 12550758555) (lf 12550758555)) (node (lf 942181) (lf 945860937054306354) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 101166478721066) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 127557442535506) (lf 11074183301)) (node (lf 1351843) (lf 1008913531397734458) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 8117306057544056471560) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 3424599) (lf 1140973579) (lf 1140973579)) (node (lf 131954281660560) (lf 105562780467216) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810643) (lf 7896134315027861192776) (lf 1810643) (lf 1810643)) (node (lf 2007157) (lf 9002758786880050085908) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 109964249595939) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 9150449835259330035736) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 909817289648930852) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164982626875818004) (lf 13087703092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980025501) (lf 105565196386356) (lf 16980025501) (lf 16980025501)) (node (lf 1990891) (lf 1004418177973239864) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 990889780730953778) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13356032135) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 981894683016511560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 7379535397975390371892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 801715507710803976) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 8264952072126085890064) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 9298122896727891165262) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 9932668948) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 918841536031588368) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542169) (lf 102265050841116) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 1004400584578973734) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 11006738468) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 14631067738) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 119858981978166) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1004413780866187334) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 101162318069816) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 13556596804) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 981891932828155950) (lf 1826967) (lf 1826967)) (node (lf 42336097181701) (lf 136352327729216) (lf 42336097181701) (lf 42336097181701)) (node (lf 1908841) (lf 1826924) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609028) (lf 3547567) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053944579064422562) (lf 1080981571400237142) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285601153092) (lf 9298167918430513791028) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380161132323242088) (lf 111059801817096) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3178869) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 7084252369413516525592) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101141145) (lf 105012487815176) (lf 15101141145) (lf 15101141145)) (node (lf 16712130743) (lf 9003056024455457079316) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 963859940656201752) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405433594008) (lf 7896071240443822080028) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827035) (lf 14966669354) (lf 1827035) (lf 1827035)) (node (lf 17249050845) (lf 91266713419814) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1089541) (lf 3490077) (lf 127556637229126) (lf 1089541)) (node (lf 15100813469) (lf 918841538581725238) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 8559955857719852957704) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758603403) (lf 3359055) (lf 13758603403) (lf 13758603403)) (node (lf 16040452263) (lf 7084234350616960499728) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 6789140490831622602772) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931263069331460) (lf 3416479) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1499191) (lf 123155503644696) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 1004403881905946644) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130805) (lf 7305712384087305895972) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127515) (lf 927848736091652124) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 9298275991627431346204) (lf 138001260109995) (lf 138001260109995)) (node (lf 843811) (lf 122607492759602) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 108863060230186) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 134155183489116) (lf 2617319431)) (node (lf 1351717) (lf 918839888039215168) (lf 1351717) (lf 1351717)) (node (lf 1477237857281687620) (lf 138553498501216) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1126030764498567338) (lf 6789149491433807593480) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301723147) (lf 3359067) (lf 5301723147) (lf 5301723147)) (node (lf 32439284441139) (lf 119856431841296) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 9298140907827865796680) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681444) (lf 9002776801278559600660) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910035) (lf 119859854393379) (lf 1677910035) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 9298077831044803428376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 1004403882979688484) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056315) (lf 1044925280483311652) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 13087752250) (lf 10537361557) (lf 10537361557)) (node (lf 138551351525532) (lf 117659824472116) (lf 138551351525532) (lf 138551351525532)) (node (lf 8929278100447367282850) (lf 122608834625604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 8560181060790966075442) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133315338245) (lf 3506487) (lf 40133315338245) (lf 40133315338245)) (node (lf 127005875364007) (lf 1135017070347386952) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 7527136372163099492404) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960495) (lf 101164197019656) (lf 7449960495) (lf 7449960495))) (node (node (lf 149535729000462) (lf 3309923) (lf 149535729000462) (lf 149535729000462)) (node (lf 8929061900174174208146) (lf 7600896307069098344464) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205941) (lf 81371108769812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13745439023113) (lf 1008913528579162128) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511056563710617616408) (lf 113260167282716) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101305037) (lf 1004413778718703654) (lf 15101305037) (lf 15101305037)) (node (lf 9298289549712696230074) (lf 9003056033251550101540) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 15033172035) (lf 221199) (lf 221199)) (node (lf 1441222253865320480) (lf 138550679928886) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 1004423676470984774) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 111063023042616) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 15570108484) (lf 1335429)) (node (lf 2214830097) (lf 1135014320159031342) (lf 2214830097) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 117661166649416) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 122609640243282) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033517067) (lf 3260741) (lf 5033517067) (lf 5033517067)) (node (lf 7315218469) (lf 1080983770423492698) (lf 7315218469) (lf 7315218469)) (node (lf 14765629642) (lf 7527172404258653405242) (lf 14765629642) (lf 14765629642)) (node (lf 1657395039200723048) (lf 127552476479496) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 12148170901) (lf 9150287705672744402968) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 9127583752) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 747687702660694052) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 1080971123154092056) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922204) (lf 1004403883919212594) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056887) (lf 115459861659686) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 9003056051943247773766) (lf 2483200005)) (node (lf 12953329809) (lf 1008913531129298998) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 6272631650169745866760) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13758603397) (lf 3490127) (lf 13758603397) (lf 13758603397)) (node (lf 8781505959233624260750) (lf 6641530507245635469328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 9298167925027583557696) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 90169885884436) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 6862999526919656341528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 12819005460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130745) (lf 828752495953510436) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 14698111115) (lf 14698111115)) (node (lf 12953542813) (lf 109962840309806) (lf 12953542813) (lf 12953542813)) (node (lf 1925349) (lf 122607895085112) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 134151828045866) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 990907373990936658) (lf 9597689991)) (node (lf 125906229436549) (lf 981891934036115520) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012041) (lf 6862999539014284247086) (lf 15638012041) (lf 15638012041)) (node (lf 8389501035) (lf 93467615510536) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956871) (lf 3277149) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 138548129792016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482261) (lf 9298276015816687157320) (lf 16443482261) (lf 16443482261)) (node (lf 13724936101522781798452) (lf 97866467393556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 10939924496) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 9298140881439586730008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 11006369828) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8255332443) (lf 8117459195324550135844) (lf 8255332443) (lf 8255332443))) (node (node (lf 14832345243) (lf 13423108168) (lf 14832345243) (lf 14832345243)) (node (lf 532543) (lf 136351522422836) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 778308) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 11946262578) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 1008918479804039244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 7600977391653600460852) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 9002839845076273135624) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187983) (lf 3260777) (lf 1187983) (lf 1187983)) (node (lf 31339638579221) (lf 9298023783451228373008) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040023) (lf 9298276029010826690656) (lf 2040023) (lf 2040023)) (node (lf 16980549813) (lf 8560181044298291658772) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 878287699444989976) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 131951865233436) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890863261) (lf 14966636582) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727329366109) (lf 765703200681836582) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 16644333688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 119859250413626) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 14966931530) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 9003056044246666379320) (lf 90117)) (node (lf 1826977) (lf 878301994572759086) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 14966997074) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 7181033515) (lf 981897981551394894) (lf 7181033515) (lf 7181033515)) (node (lf 8634058123378647646346) (lf 8265069185507607035956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 74774039003144) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 9150566924451595370512) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843401) (lf 1826879) (lf 1843401) (lf 1843401)) (node (lf 8121147495) (lf 120956211920916) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 878301993096364056) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297241) (lf 7527082315773431414812) (lf 136901614297241) (lf 136901614297241)) (node (lf 9298167940976811278492) (lf 860285396771553322) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020088513050675347548) (lf 9002812839971183280166) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597575) (lf 3424537) (lf 120953527566404) (lf 1597575)) (node (lf 6509830169) (lf 963877534721294388) (lf 6509830169) (lf 6509830169)) (node (lf 43435608825863) (lf 138551887888456) (lf 43435608825863) (lf 43435608825863)) (node (lf 13282196226605860028488) (lf 6051198663690790535176) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11476787339) (lf 3260743) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 8855337980866691924032) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 9003001974662858768392) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 3473785) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622741) (lf 102264782405656) (lf 12416622741) (lf 12416622741)) (node (lf 67626072629275) (lf 1004392886789505044) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528306077753) (lf 6567806592340562624548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 878297595318222876) (lf 6107127827) (lf 6107127827)) (node (lf 12550824107) (lf 8043699236229295472668) (lf 12550824107) (lf 12550824107)) (node (lf 17248821469) (lf 12819251250) (lf 17248821469) (lf 17248821469)) (node (lf 974911) (lf 97867943788586) (lf 974911) (lf 974911)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 990902975944425546) (lf 11074084997)) (node (lf 319523) (lf 918841538850160698) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 138552827412566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 7453223270889304653832) (lf 7315742763) (lf 7315742763))) (node (node (lf 112160656146564) (lf 3277139) (lf 112160656146564) (lf 112160656146564)) (node (lf 12886327440) (lf 8264843985735028801552) (lf 12886327440) (lf 12886327440)) (node (lf 16309248211) (lf 8855355999663247949896) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190661) (lf 107212852977692) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 7379562404179991855128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 105013293449236) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 828752498637864996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129505521685) (lf 12080021539) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953493661) (lf 136351119769646) (lf 12953493661) (lf 12953493661)) (node (lf 1990887) (lf 12348809272) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 891810587452407858) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 9298077843139431333934) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389501005) (lf 97865662087176) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 102816485367955) (lf 7600869285471334072336) (lf 102816485367955) (lf 102816485367955)) (node (lf 12617996332616565440534) (lf 9298167931624653324364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549875) (lf 828743702544842772) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159251) (lf 878304191582781456) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 95667980976156) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 122606553235492) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 115459727441956) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345237) (lf 13825761358) (lf 14832345237) (lf 14832345237)) (node (lf 1564859) (lf 112162400469046) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 14966161476) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 12348588088) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155655) (lf 3375377) (lf 945864778902454340) (lf 155655)) (node (lf 1826971) (lf 918841538044854318) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 119859653066816) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 15571083368) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3473729) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167055019) (lf 1135020368882270286) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710789) (lf 8265123228703135580212) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 7748524298456525225992) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 6420169582758764707864) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1646745) (lf 1004393985495842824) (lf 1646745) (lf 1646745)) (node (lf 16712130803) (lf 8560280123490093989908) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715631349909) (lf 918823944382414872) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 9297969746852769595420) (lf 136902151184537) (lf 136902151184537)) (node (lf 778327) (lf 122606955561002) (lf 778327) (lf 778327)) (node (lf 16980599005) (lf 909818389160558630) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335443) (lf 3375389) (lf 134148204101700) (lf 1335443)) (node (lf 10805813401) (lf 1135014320561684532) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821735768226848834) (lf 123158993305676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789388489) (lf 7305577260705321746440) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 3162443) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 5756068777307456864272) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998050958) (lf 8265069192104676802624) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896979) (lf 6125057704176870785044) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836931263069331474) (lf 3219847) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16443154597) (lf 113259898847256) (lf 16443154597) (lf 16443154597)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 9002776810074652622884) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 878307490923020316) (lf 10537361555) (lf 10537361555)) (node (lf 16845856939) (lf 9150566931048665137180) (lf 16845856939) (lf 16845856939)) (node (lf 876647) (lf 1004418177570586674) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 8117396148228301717546) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3162407) (lf 14093746258) (lf 1105927)) (node (lf 1368227) (lf 1116999922454822970) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 138553095848026) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 8560027915313891016712) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973575) (lf 3473751) (lf 1140973575) (lf 1140973575)) (node (lf 131954281660560) (lf 109960827043856) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007251) (lf 9150512912042392404040) (lf 2007251) (lf 2007251)) (node (lf 68727597867123) (lf 6567806583544469602324) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12147990677) (lf 112163272884259) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 9298023787849274884120) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 1004393987374891044) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018041) (lf 11006410788) (lf 17249018041) (lf 17249018041))) (node (node (lf 1279072873855819802) (lf 12215148598) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 105565599989916) (lf 109963242962996) (lf 105565599989916) (lf 105565599989916)) (node (lf 1925315) (lf 990896933730746424) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 1044932977064706098) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 1008916280780783688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233316286277107722) (lf 7527109350565335220276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 8855247882485865283600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577650887) (lf 8265123247394833252438) (lf 16577650887) (lf 16577650887)) (node (lf 16980582645) (lf 945837291111743508) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429905047) (lf 927848735286345744) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023605) (lf 105563585773596) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766861) (lf 1004403883113906214) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846250203) (lf 134151425392676) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 1441187619047669792) (lf 123157516910646) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638241445) (lf 13288333382) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 108863999754296) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 990902974870536260) (lf 1106053)) (node (lf 1826959) (lf 1008913530592428078) (lf 1826959) (lf 1826959)) (node (lf 11953940561512800755778) (lf 138551351017536) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642343) (lf 16376127604) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3178821) (lf 1138699) (lf 1138699)) (node (lf 1053937981793255562) (lf 1117010368419266646) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1495245658989871172) (lf 9298239976024551850036) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 13577380161132323242088) (lf 8117477194329896861704) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8043483061248158040088) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950489) (lf 122604673859592) (lf 16711950489) (lf 16711950489)) (node (lf 16577880279) (lf 1098959680724369428) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349897) (lf 963877532842246168) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116994424628740248) (lf 8043645193033766928412) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827031) (lf 945860936517435434) (lf 1827031) (lf 1827031)) (node (lf 16980549853) (lf 108862791794726) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 13288439878) (lf 1409359877)) (node (lf 10805780625) (lf 927848737836482614) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768159698950) (lf 123159127523406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 666607518889443336) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537279621) (lf 3408207) (lf 10537279621) (lf 10537279621)) (node (lf 16040452239) (lf 8264825971336519286800) (lf 16040452239) (lf 16040452239)) (node (lf 63228026216531) (lf 9298140903429819285568) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 738671707312914452) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 3506557) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 131951596797976) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 105013293121556) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 97867541135396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 963877533110681628) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 98967723868206) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1098983324385181746) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 120957688315946) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764803079) (lf 3162411) (lf 15570141288) (lf 4764803079)) (node (lf 3557072901) (lf 918841539252813888) (lf 3557072901) (lf 3557072901)) (node (lf 1477220814650114056) (lf 136355548954736) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727060930667) (lf 91268592222216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723143) (lf 3391835) (lf 5301723143) (lf 5301723143)) (node (lf 63225610018867) (lf 123154966773776) (lf 63225610018867) (lf 63225610018867)) (node (lf 2007261) (lf 9150593976835685220424) (lf 2007261) (lf 2007261)) (node (lf 112434676557187077582389300) (lf 6789203541226405904404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3691192343) (lf 136352529055779) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 8265123213309972791320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 122606552907812) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615731) (lf 90167201792036) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361557) (lf 12886237248) (lf 10537361557) (lf 10537361557)) (node (lf 138550948823196) (lf 119858847760436) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876069) (lf 111055641018431) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 9002902918560800620594) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133852209157) (lf 3178809) (lf 40133852209157) (lf 40133852209157)) (node (lf 819750800901554310) (lf 927853686511222860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 7527172400960118521908) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 8117396129536604045320) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784712) (lf 3342691) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 8043618164838932889616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 9298276025712291807322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 1098959680724041748) (lf 16712114357) (lf 16712114357))) (node (node (lf 31337759301653) (lf 1080971122617221136) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511308769138242404404) (lf 117658213859356) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16980386013) (lf 11140587558) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1098968476817391652) (lf 2072701) (lf 2072701))) (node (node (lf 516123) (lf 15033983072) (lf 516123) (lf 516123)) (node (lf 1581241) (lf 105565599039546) (lf 1581241) (lf 1581241)) (node (lf 7449944167) (lf 122608834936902) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 8117477220718175928376) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 884804) (lf 1597573)) (node (lf 4362346525) (lf 878304193998700596) (lf 4362346525) (lf 4362346525)) (node (lf 11953940561512599404548) (lf 119860189937736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 1098993770618060882) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171595) (lf 3293509) (lf 1171595) (lf 1171595)) (node (lf 164933992267812) (lf 1117012567442522202) (lf 164933992267812) (lf 164933992267812)) (node (lf 43435743043599) (lf 8265042167208377647162) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 9127690248) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 16443154611) (lf 9297861658262689251352) (lf 16443154611) (lf 16443154611)) (node (lf 51133398278219) (lf 14966390792) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 91270471270436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6789122479188201341064) (lf 1116999920173121560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11584834533905444192282) (lf 8043681221830785957916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457348640) (lf 105015306387506) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056879) (lf 127554489745446) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 120959835799626) (lf 4630683653)) (node (lf 15100813457) (lf 1080971125167358006) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 119861129461846) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621449416) (lf 6567779555349635563528) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 85771571773572) (lf 3539279) (lf 85771571773572) (lf 85771571773572)) (node (lf 12953444497) (lf 6862891436130552741904) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 9150666030031676768320) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 8117306064141126238228) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 3408255) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 7527082313574408159256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9932890132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 7305739405685070168100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 1116999920441557020) (lf 14698373275) (lf 14698373275)) (node (lf 16980123835) (lf 112161863598126) (lf 16980123835) (lf 16980123835)) (node (lf 1990885) (lf 1004411580903374904) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 990885383758381098) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10134560903) (lf 3506479) (lf 1044956067077619804) (lf 10134560903)) (node (lf 98967120789636) (lf 1008913531800387648) (lf 98967120789636) (lf 98967120789636)) (node (lf 127556839325832) (lf 7527082325669036064814) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584194661) (lf 9002776794681489833992) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745239183) (lf 3293533) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 6641611572038928285712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259220) (lf 8043744298613848326220) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936103172250566708) (lf 8560090972305744085012) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893331) (lf 13087408144) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 8855446045267516456984) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441746460) (lf 12819136548) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8255266907) (lf 8560181053094384680996) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805813397) (lf 13422362691) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 138550545711156) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1826884) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 134152364916786) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740205138888510980100) (lf 3391803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 1080976073842098252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 7896125296833490157620) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 891787497708224520) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 3309929) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864371) (lf 7527172381168909221904) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761433) (lf 9298276037806919712880) (lf 1761433) (lf 1761433)) (node (lf 16443547829) (lf 9002902902068126203924) (lf 16443547829) (lf 16443547829))) (node (node (lf 31338296188937) (lf 10939990040) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107974297) (lf 136349911810076) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103322218653) (lf 1004418176765280294) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 93469628776486) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 16644595832) (lf 1319067) (lf 1319067)) (node (lf 17248559289) (lf 123157785346106) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 1004418179181199434) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 12348915768) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 1098979471933669432) (lf 155653)) (node (lf 1269911) (lf 878304193596047406) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 14764728412) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432581) (lf 3375425) (lf 84122371432581) (lf 84122371432581)) (node (lf 3959775243) (lf 1008919579315667022) (lf 3959775243) (lf 3959775243)) (node (lf 8634058124478159274122) (lf 8855364995867386429492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1098953083654275080) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 9150593946049359642640) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040033) (lf 666607518017028104) (lf 2040033) (lf 2040033)) (node (lf 8121147479) (lf 127553281785876) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 878304192119652376) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 8043591149838238384156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 1004400584847409194) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824900700) (lf 101166210285606) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1204363) (lf 3473689) (lf 1098999263142838340) (lf 1204363)) (node (lf 4362346513) (lf 981891933230809140) (lf 4362346513) (lf 4362346513)) (node (lf 56630687899719) (lf 113263388508236) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 6567707497755597504520) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1117024662070427760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 9150503900445091135552) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 1044909887589253128) (lf 8255348851) (lf 8255348851))) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443187381) (lf 105563317338136) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357961290) (lf 747678908379611156) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710259515496) (lf 765702101170208804) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644171) (lf 878300893853155356) (lf 3959644171) (lf 3959644171)) (node (lf 12550824091) (lf 9298077833243826683932) (lf 12550824091) (lf 12550824091)) (node (lf 1153045214564941984) (lf 11946156082) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 9002812842170206535722) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1220741) (lf 3260709) (lf 1044946171472969802) (lf 1220741)) (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 123159932829786) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 90169080578056) (lf 7181262891) (lf 7181262891))) (node (node (lf 112160656195716) (lf 3359063) (lf 112160656195716) (lf 112160656195716)) (node (lf 16107700398) (lf 9150287701274697891856) (lf 16107700398) (lf 16107700398)) (node (lf 14698569875) (lf 9150503904843137646664) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 8117315071340380995604) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876933) (lf 107214463729699) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 7527136356769936703512) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 122605479493652) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712114361) (lf 9002839860469435924516) (lf 16712114361) (lf 16712114361))) (node (node (lf 1279039888305635348) (lf 12080930868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16980123829) (lf 138550143057966) (lf 16980123829) (lf 16980123829)) (node (lf 1892547) (lf 14966784056) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 909824986230325298) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 11208417415) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 927851487487967304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060747) (lf 9150512897748741242926) (lf 50032947060747) (lf 50032947060747)) (node (lf 110016824881924623630630988) (lf 8117369107938839773192) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706439) (lf 3473761) (lf 13892706439) (lf 13892706439)) (node (lf 133603213615283) (lf 7896017190651223769104) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248672278) (lf 9298239989218691383372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576181) (lf 891794094777991188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642899) (lf 878307490117713936) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 98966515908636) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853197) (lf 1099000915631702052) (lf 14832853197) (lf 14832853197)) (node (lf 16980598971) (lf 120957285662756) (lf 16980598971) (lf 16980598971))) (node (node (lf 1810589) (lf 13826023502) (lf 1810589) (lf 1810589)) (node (lf 1564855) (lf 113261912113206) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 134153237332036) (lf 7852564517) (lf 7852564517)) (node (lf 17249018081) (lf 990893079265837112) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3408145) (lf 108858899480644) (lf 548871)) (node (lf 1237135) (lf 927848737299611694) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1564780) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3506497) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204361715851) (lf 981902379597906006) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625469003) (lf 8855419039062914973748) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 8117459179931387346952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 6641530511643681980440) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2039961) (lf 1004400582565707784) (lf 2039961) (lf 2039961)) (node (lf 16712130791) (lf 990873289130475540) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 918841536568459288) (lf 10805780629) (lf 10805780629)) (node (lf 864792845495992472) (lf 7527136358968959959068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778319) (lf 1004411579963850794) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 11140628518) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3391773) (lf 111063962566726) (lf 1597587)) (node (lf 10805813393) (lf 878307492667850806) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 131955086458956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 81372987424776) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537279627) (lf 3244363) (lf 10537279627) (lf 10537279627)) (node (lf 16040452267) (lf 83572547584016) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998018190) (lf 8265105220901695832128) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 6272631656766815633428) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836929063844724740) (lf 3375485) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16443154581) (lf 117657945423896) (lf 16443154581) (lf 16443154581)) (node (lf 121510733373595) (lf 860285395295158292) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 6789203550022498926628) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361547) (lf 900827138327379996) (lf 10537361547) (lf 10537361547)) (node (lf 16845856923) (lf 9298140883638609985564) (lf 16845856923) (lf 16845856923)) (node (lf 942183) (lf 990896933328093234) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 8560118005998136262698) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 127558113624156) (lf 1006706695)) (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 131956428636256) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 738665112927502344) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3490135) (lf 3154255887) (lf 3154255887)) (node (lf 16107700368) (lf 112159850332176) (lf 16107700368) (lf 16107700368)) (node (lf 1728661) (lf 8265123239698251857992) (lf 1728661) (lf 1728661)) (node (lf 68727597867109) (lf 93468420816916) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6641530511650192507012) (lf 113262784528419) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 8855355973274968883224) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398229021) (lf 1004396186398179364) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712016057) (lf 945846087204765732) (lf 16712016057) (lf 16712016057))) (node (node (lf 1279072873654468628) (lf 13087719478) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138551351525556) (lf 112162266251316) (lf 138551351525556) (lf 138551351525556)) (node (lf 1925283) (lf 122607895412792) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 97863783186482) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 8043618184630142189620) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 828737102790721544) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 3162467) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273753084066) (lf 9297969740255699828752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430036119) (lf 9298140915524447191126) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028021) (lf 990873288056537108) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7896026202252887867526) (lf 963877532305375248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279119897) (lf 109961632350236) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733389981) (lf 122606687125542) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846250171) (lf 990882085223497764) (lf 16846250171) (lf 16846250171))) (node (node (lf 516129) (lf 15033172003) (lf 516129) (lf 516129)) (node (lf 1441222253865320504) (lf 131953610063926) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547813) (lf 14966898758) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 8560181064089500958776) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 14093533252) (lf 1138821)) (node (lf 8191210140627507527822) (lf 1080971124630487086) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953832472922519257092) (lf 112163608428616) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 16375513183) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578863022218) (lf 1135024766928781398) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495254456089550922) (lf 7084387493895012302902) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1657386792662171752) (lf 115457848393736) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 3277173) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 8264843990133075312664) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711753881) (lf 1004411577682149384) (lf 16711753881) (lf 16711753881)) (node (lf 16577880247) (lf 6567788577942053109796) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780617) (lf 981891931351760920) (lf 10805780617) (lf 10805780617)) (node (lf 1116998273120780440) (lf 8265006121918684200988) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827023) (lf 1098983323848310826) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 891803992932794406) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 134153707094086) (lf 2483101701)) (node (lf 12953329817) (lf 963877534855512118) (lf 12953329817) (lf 12953329817)) (node (lf 127007486189767) (lf 131955220676686) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 9002677715489687502856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758505093) (lf 3440975) (lf 13758505093) (lf 13758505093)) (node (lf 96218744414351) (lf 85771570872336) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618214931) (lf 8855446067257749012544) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 7305649324896429572116) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 136349643374616) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 122605479165972) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130793) (lf 8560090981101837107236) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 100067235512366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 127554758180906) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 134155988795496) (lf 4764852231)) (node (lf 6778429477) (lf 927848738507571264) (lf 6778429477) (lf 6778429477)) (node (lf 15638012103) (lf 138554572243056) (lf 15638012103) (lf 15638012103)) (node (lf 7584194667) (lf 6789167505832317108232) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301985295) (lf 3490139) (lf 5301985295) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 131951059927056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810581) (lf 9298167929425630068808) (lf 1810581) (lf 1810581)) (node (lf 13724936103172250681396) (lf 801722102096216084) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838675991) (lf 878285499884830736) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 8855419023669752184856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1004411579561197604) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 1098968476817063972) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286299) (lf 13087801408) (lf 1286299) (lf 1286299)) (node (lf 138551351476380) (lf 123157382692916) (lf 138551351476380) (lf 138551351476380)) (node (lf 7315726437) (lf 122609103093828) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 120958225186866) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40133852274697) (lf 3211577) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035927981531652258) (lf 963882483530252364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 8855337974269622157364) (lf 120410282221707) (lf 120410282221707)) (node (lf 110620845065368920025317422) (lf 8560117987306438590472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 149535729000456) (lf 3178857) (lf 149535729000456) (lf 149535729000456)) (node (lf 1482805) (lf 8043645186436697161744) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 9150666047623862812768) (lf 1843415) (lf 1843415)) (node (lf 16980549861) (lf 108861583835156) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143619751945) (lf 1116999919636250640) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511308765289750364184) (lf 119857237147676) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101304989) (lf 12819152934) (lf 15101304989) (lf 15101304989)) (node (lf 68727732084845) (lf 6567806593440074252326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 188431) (lf 16107462768) (lf 188431) (lf 188431)) (node (lf 1581217) (lf 109963645616186) (lf 1581217) (lf 1581217)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 909828287046959160) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 16375513156) (lf 1138823)) (node (lf 6509830173) (lf 878307492533633076) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 1099000918718709842) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1269899) (lf 3342661) (lf 1269899) (lf 1269899)) (node (lf 20133543978) (lf 1135026965952036954) (lf 20133543978) (lf 20133543978)) (node (lf 12322848423038629232654) (lf 9298077849736501100602) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194345) (lf 134149546344456) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 95667712540696) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278171) (lf 945860934235734024) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 7748380198661611896868) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 8265042150715703230492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12987084341976450695200) (lf 122607492431922) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 11140956198) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 127556905664586) (lf 4630814725)) (node (lf 15101075617) (lf 1116999922186387510) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 123159664394326) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 918820095555354756) (lf 3162451) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 16174817455) (lf 7084252365015470014480) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668770955282) (lf 9298276011418640646208) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 3441023) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 8043591147639215128600) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 14966489108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 101166076067876) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550840477) (lf 113261375242286) (lf 12550840477) (lf 12550840477)) (node (lf 1876163) (lf 1004413779926663224) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 101167015591986) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 11208302727) (lf 11208302727)) (node (lf 125356406513826) (lf 1080971125838446656) (lf 125356406513826) (lf 125356406513826)) (node (lf 1663051) (lf 8043591159733843034158) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 6789203534629336137736) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 3318163) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406267060242) (lf 6715425569931664982032) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 9298122895628379537484) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 801722104780570644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 9150593950447406153752) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 11006631972) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 9002902910864219226148) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319069) (lf 13423370312) (lf 1319069) (lf 1319069)) (node (lf 516151) (lf 102266795671606) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 115461539381316) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 9003056040948131495986) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9740205143286557491204) (lf 3440955) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1117004870861127756) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 8265060178308352278580) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 9127362568) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187977) (lf 3244397) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 9150485859658302554128) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255833) (lf 122606687084582) (lf 15101255833) (lf 15101255833)) (node (lf 9298276040563618513076) (lf 111060607123476) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330428900450345598996) (lf 13087473688) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297269) (lf 138548935098396) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353229) (lf 1004423674323501094) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025499227619436) (lf 9002776811174164250662) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1319063) (lf 16912769148) (lf 1319063) (lf 1319063)) (node (lf 17248559265) (lf 131953878499386) (lf 17248559265) (lf 17248559265)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 134152767569976) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 909835981346619460) (lf 286725)) (node (lf 1269903) (lf 878307492130979886) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 113262583201856) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 14967079004) (lf 16040911047) (lf 16040911047))) (node (node (lf 684626317392527492) (lf 3408193) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 1080977173353726030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 9298086853637220974644) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 7453376393276635529224) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3441009) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 9298275985030361579536) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843353) (lf 1004384089891045384) (lf 1843353) (lf 1843353)) (node (lf 8121147447) (lf 9932996628) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 136902151184565) (lf 8264952078723155656732) (lf 136902151184565) (lf 136902151184565)) (node (lf 794719) (lf 1004403883382341674) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 8117396146029278461990) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335435) (lf 3490073) (lf 127550597431364) (lf 1335435)) (node (lf 6509830161) (lf 1008913530995081268) (lf 6509830161) (lf 6509830161)) (node (lf 47833655336967) (lf 117661435084876) (lf 47833655336967) (lf 47833655336967)) (node (lf 132506789404873) (lf 6789068426640514777096) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 3342663) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1135039060579942512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998051014) (lf 9298077853035035983936) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 9003056017858387312648) (lf 7852679251) (lf 7852679251))) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 109961363914776) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 1004393986301149204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 7453250307880231714852) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107127819) (lf 878301993364799516) (lf 6107127819) (lf 6107127819)) (node (lf 16845856947) (lf 8043744272225569259548) (lf 16845856947) (lf 16845856947)) (node (lf 843877) (lf 14966734898) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 828755794488393770) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1351813) (lf 3309861) (lf 120960372670546) (lf 1351813)) (node (lf 417827) (lf 981891933633462330) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 131956025983066) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 7748371176069194350600) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 16107552912) (lf 98965710602256) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 9298077857433082495048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 747678909252026388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147957909) (lf 107214597963811) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 8265006119719660945432) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 1098983322371915796) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018089) (lf 891802890871013412) (lf 17249018089) (lf 17249018089))) (node (node (lf 10478164982626875818004) (lf 12080144436) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980123805) (lf 100067638165556) (lf 16980123805) (lf 16980123805)) (node (lf 1892515) (lf 945860937456959544) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 11945934898) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 963880284506996808) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033081278475) (lf 9298140893534214635566) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 8560090965708674318344) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3490145) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 8043591143241168617488) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 8265105228598277226574) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662517) (lf 909808493555908628) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282159239) (lf 900827137522073616) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 100066027552796) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 1004396186532397094) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 127554355527716) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 14362894422) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 117659958689846) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 134155384815684) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 1044936275599589432) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 1098987168514752580) (lf 286739)) (node (lf 1564823) (lf 963877534318641198) (lf 1564823) (lf 1564823)) (node (lf 55530505183301) (lf 131954281152576) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 884831) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609030) (lf 3522881) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 837765199679471754) (lf 1008923977362178134) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468997) (lf 9298140896832749518900) (lf 59929625468997) (lf 59929625468997)) (node (lf 70926084186217) (lf 9002902895471056437256) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 12416622771) (lf 6862891440528599253016) (lf 12416622771) (lf 12416622771)) (node (lf 16711950537) (lf 1004403881100640264) (lf 16711950537) (lf 16711950537)) (node (lf 16712130775) (lf 1044916484659019796) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876937) (lf 927848735823216664) (lf 10268876937) (lf 10268876937)) (node (lf 1116998273120780468) (lf 7600923335263932383260) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843423) (lf 12819185706) (lf 1843423) (lf 1843423)) (node (lf 17249050869) (lf 990883183661187110) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 8117477228414757322822) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 900827140072210486) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 8117233999950018412552) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758505099) (lf 3391821) (lf 13758505099) (lf 13758505099)) (node (lf 11745419407) (lf 6641512492847125954576) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 9298122889031309770816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 6567779561946705330196) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182836931262867980292) (lf 3391869) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 119856968712216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003542139035) (lf 1004400583371014164) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 801730898189238308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 918841536836894748) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 9150593952646429409308) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 105015306715186) (lf 843843) (lf 843843)) (node (lf 2105535) (lf 11409063978) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 14764834908) (lf 1543577607)) (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 136354475212896) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 9002749773083725561864) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3539287) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 9150566955237920948296) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867061) (lf 8117333085738890510356) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 117660831105059) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 9150503878454858579992) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 1004400584444756004) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 990882084149559332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279072873855819796) (lf 12483584058) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1135012671697354908) (lf 113261777895476) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1990851) (lf 1099000916973879352) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 1098976173398458418) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059360903) (lf 1117002671837872200) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509478091) (lf 8855274923874838855732) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960527) (lf 7305739390291907379208) (lf 7449960527) (lf 7449960527))) (node (node (lf 149534722342920) (lf 3260771) (lf 149534722342920) (lf 149534722342920)) (node (lf 8929043885775664726162) (lf 7527109330774125920272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650839) (lf 9298167937122211463254) (lf 16577650839) (lf 16577650839)) (node (lf 16712114405) (lf 1044916484390289428) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 981891930814890000) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 112160655638556) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 1044925280752042020) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 15033720928) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 136351656640566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134155989721252) (lf 1004418178912763974) (lf 134155989721252) (lf 134155989721252)) (node (lf 3162371) (lf 891813888537444408) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 14764703812) (lf 1204357)) (node (lf 2214830105) (lf 1116999921649516590) (lf 2214830105) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 113263120072776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 16376389748) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033287691) (lf 3227973) (lf 5033287691) (lf 5033287691)) (node (lf 8633913991695749628042) (lf 1008926176385433690) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832738507) (lf 7527172402059630149686) (lf 14832738507) (lf 14832738507)) (node (lf 1657395039200723052) (lf 120955406614536) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 12148170917) (lf 8855139800492854706200) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867253129368) (lf 12818907144) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120764056) (lf 9150449837458353291292) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1843297) (lf 1099000916034355242) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 111061815083046) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 990900776921169990) (lf 4630585349)) (node (lf 15100813465) (lf 981891933365026870) (lf 15100813465) (lf 15100813465)) (node (lf 113812943986823) (lf 136353267253326) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 6125057697579801018376) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13758603409) (lf 3457359) (lf 13758603409) (lf 13758603409)) (node (lf 131403384971407) (lf 6420169578360718196752) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668972421186) (lf 9150593972437638709312) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 7453223277486374420500) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876947) (lf 3359103) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 138548666662936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 1004411578487455764) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 801730900873592868) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 12550627467) (lf 12550627467)) (node (lf 12953542837) (lf 105564793733166) (lf 12953542837) (lf 12953542837)) (node (lf 1892581) (lf 105015709040696) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 11409391658) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 16375513196) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 963877535526600768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 138555109113976) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 765686708007419912) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956875) (lf 3539291) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 136349106503696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2007189) (lf 9298239987019668127816) (lf 2007189) (lf 2007189)) (node (lf 13724918087124272316468) (lf 7305712375291212873748) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659591) (lf 878287698908119056) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 9150566928849641881624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 1004413778584485924) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 108862657576996) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 13422362659) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1564740) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 127555295051826) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9739988966106397196292) (lf 3277113) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 981896882039767116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 9298059832039456702516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 828737105475076104) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956873) (lf 3211625) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579237) (lf 8265006115321614434320) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761481) (lf 9298240000213807661152) (lf 1761481) (lf 1761481)) (node (lf 139104664461493) (lf 7748524305053594992660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338296188949) (lf 1135014318145765392) (lf 31338296188949) (lf 31338296188949)) (node (lf 11511308769138242387992) (lf 123155772080156) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 139103322218701) (lf 11140849702) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889558125) (lf 6789167522324991524902) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 516119) (lf 16107724912) (lf 516119) (lf 516119)) (node (lf 2105537) (lf 112162668904506) (lf 2105537) (lf 2105537)) (node (lf 7047274567) (lf 13556768842) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 120958627840056) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 990907372917112900) (lf 1204359)) (node (lf 2214797329) (lf 900827139937992756) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 131954818023496) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 134153237332076) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1400971) (lf 3162439) (lf 1400971) (lf 1400971)) (node (lf 20133543972) (lf 1080987068958376032) (lf 20133543972) (lf 20133543972)) (node (lf 12322920488879339945998) (lf 7527172407557188288576) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 8117513223126915891208) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 98966247473176) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694859) (lf 1098983321566609416) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393833) (lf 747687705345048612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 10940022812) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 9150485866255372320796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695200) (lf 1004411580500721714) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 1044926380263669798) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1122437) (lf 3522847) (lf 13556875338) (lf 1122437)) (node (lf 8265006124671490523280) (lf 1135014320695902262) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7896134315035445444742) (lf 131955757547606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 738665110243147784) (lf 7449976939) (lf 7449976939))) (node (node (lf 112159850840196) (lf 3195219) (lf 112159850840196) (lf 112159850840196)) (node (lf 16174669969) (lf 7600761199080276983824) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 7896125307828606435400) (lf 14698602707) (lf 14698602707)) (node (lf 16577880243) (lf 738671709997269012) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 8264952076524132401176) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 8117396144929766834212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 11678277678) (lf 1286173) (lf 1286173)) (node (lf 16980074677) (lf 123156980039726) (lf 16980074677) (lf 16980074677)) (node (lf 1876131) (lf 12348547128) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 8560118010396182773810) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 13355786375) (lf 13355786375)) (node (lf 125355399856260) (lf 1116999922857476160) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 8264952088618760306734) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533805) (lf 801715505026449416) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 102816619602099) (lf 6862999522521609830416) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 9298140910026889052236) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114419) (lf 101165002326036) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282175639) (lf 878300893047848976) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 9298167903037351002136) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977997) (lf 14966620196) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599027) (lf 111061680865316) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832378013) (lf 13691543628) (lf 14832378013) (lf 14832378013)) (node (lf 516143) (lf 105565330604086) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 122609640030276) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 891813885987291192) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205143287027277830) (lf 3506491) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959808043) (lf 1135019269370642508) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 8855355988668131672116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 990866690986770440) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319057) (lf 3211631) (lf 1319057) (lf 1319057)) (node (lf 64324987412517) (lf 9298077826646756917264) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711868617) (lf 12818571332) (lf 16711868617) (lf 16711868617)) (node (lf 2023543) (lf 8117477200926966628372) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598984) (lf 878297595049787416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288719513) (lf 7895990175650529263644) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832738461) (lf 122606687453222) (lf 14832738461) (lf 14832738461)) (node (lf 14020102025499227619420) (lf 97867675353126) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319055) (lf 16913031292) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 14094426194) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 990893080339775544) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165425444a78b2a129a256c59509590d4e1f2835286af0f941ab435987ca0d621dac3e3076909e6125827884eb092c13a427b849609ea14ac24d05290ad605182b485d7093c17542ef849e0bba263c40d098d09ce12582728887102422144f38b2613ca1a8c3e506a10d561f2835485e7093c17942ed849e0bb2178c24f05e10a5e1268296888b102422244418812110221ec409087910fe204843e8903102c24044838816120a2a0c5910a8114f62c8853c8a77164429d453f8b2214fa832c40b20c916962c785a4a2df10248b7512d849a44b2858c3e52161244e1258912a31f010489d814ca31b17a437e518b82fa462647188239242208a13bc60f04ed20de41b81f8a30f00ec20c5185a23e10628c1c107229546062f4863322ff170c37e485d90ba24a448886d6919b23a4466486f924221ba8bec6d722f710648bcc89b122d45de082914aa2eb0aac0518292a2e7206c48b51718c1a18143a7516f80d2183c222516d81c6037c0174419880210628b5c01b0b7a097a8b4c5c5004643c28b3c5870fb216728b2c249008644e42db825ea2c7086c8b0c19f039120ce4488832a1b708a486d515f8466066a2d0c5870b4145763028636a2b719e433b85d0a2b30f940af8350a2af238c48fc921123d45568aa8b2506ca2c828aac36f06ce2f7a8a9c97d06de27528a8c6050c65453e8828892a29b1ea43d88794a297100401d812d223e10628a0d1411669436e2c387d90b3a436c83551498816193c2e85147808a02428a2c1fb040a066a8a1c04300ba021a8a0cc1106c62fba89fc2030422066a89ec01b0046021a89dc01f010d44e602e8278a26f183430487c285b3091c16c51358456066a868c7dd21a144ce2fb80530c3e44c603e912f91f6201e46e88068d5b102422a8603088117ee125860504e90cd62fd86ad066a16d413587ff11e544b632780ab052944ae3e386cf0efd44a62ec861ea24f1a1434085d0a24b113c2ec841884c30924130441b8bbe106a44dc8dd1135448e2f686fc9037237440d51218d3e1a743e1425b808e096a130c04704c1447e44e881d9106207288ec5c10b861dc288dc5b90b761dc2837c60f20dd12ae2c780dd095544663f685a4a22f19b41ef80cd054944563e487550cba152c3c08697222724bc498890487e31f2c1ec822907e14446336865f0d2d443e3e683ee8b3f161c3ea859ea21b17ac7a9510ba20a2052884c75f0fb61f0a883c4090b2a164c22247498e6e1d243e140a5857202940738480a20b24a442e4ce38cbe1984671502ba20a17942f0902aa20b3d4c2ee8f54a207440c80d85e320ad440e2ee85df2039440608d84c686730f7419c50ff9006225282ec3d920b943f601b8416a1f7102403180e7088909de1258069056209da86fc4090b2a437c6bc50f9814211fa87bc1b1035a11fa0b2c59302ca00bc0d5821490b324e442c50f58b0e167c0e390f391c220b6498882c8ebf1d843af85d0818b191c34440c18182005406250f1849609da877c0a1090141be125906e88fb192c240847d004e1d9c2e850ed9cfa43ae74d848b1d2143a62f486eb0c65439e0f880f0a1cb068429450e38cda1a6284dc59501ce426a870c0a10905437e0348444a1bb1d9c261853ca1b72234473c8e911cd43662f590d7808e097a86ac75d03520e7a869c3e30eda434633b87c2a19f16441f1876f0f8543361808105025d432e2ed8256a19301ec863c843100724ac40150c58eca1f0a861c1e5018543063ee8794a17f1d8c3ca50bd8fe2224a209c401082542ee3bc86d8a17300fc07e80bea16f100420d50b5912e23f648c88fc81f7077407d80baa16716fc2dc82928fef1fdc48a86d8a1631c640b58354a15f178c01d841aa15b041c09750ab843a07e42ce88351272237a854c4070d4e041c25e50a7825e2066422873b92022062397c72f0e761f0a852c1550e0a05fc39590a3904e23a449250a188b2023a84fc7630a7909762f5825c8123027c05d408f8122004c047509d8e6a1d1c3e147fb88161fea489c6050686019413c47fb8c9e02ac24047f58bae200c40387f50ff6244c47d86d70b5a187a086c09f05520a4a085c14d004a042c07f80ba821704340858214a127217449489109097424c425509b8d0e12aa84cc067005d419e127831f20cd425e0af837b033521462ca84aa8fff1ffc42848a5909e237445250958f4a1a6449b8939120522ae49488aa913f17b483e47f18fe2227a849c92911e93c9e32186411e4d214e4948852a113422401b80351e9542461f98396a117058410a5089806e00cc8458ee890e70924844437590e60dd2461c7f71185423e2fb842ea11b187c47bc7f511ed422e124803121130ca412d48638fee218a450c7f51141217e2f5825e909b2134495885ea10f24ac42650858bd23d52841c24904b542063e7872684bf092412f507f9252212a83ec24904c141ee07a880f91ca05a6485880e82cb05940b4802ea0f3059c0b1802ea0ef164406e80d9005e131429e853b0c96120283ac15d02b600ba839c763036214f2838c0cd01e512563318494a0df01a413c506d8b2211b4255506b87b20fc2834d06906d60d745f7506998220d845ef42b584960ad41475067821e1aec1775065835a06c424150638bae1c8c368506186d20dac4cd505f80c2019410a44158802105282ec22907dd) (ReplayFast.packedGroup 6 0x33407852718f720ae2937c7cb0b3949b60cf8757074149ae3f485a4a117164c84552698f9a499e835878124cb24544435239844a48e2931c13d026600ba930c27f0741497e46484e68af71f7c2bd525d80ea03ca907c1b1241d46262d0918902fd48de3eb9236a4b71f7c2bb91cca4b307c491c5257909222728e2c07523894956066827f01e2445c929c85910154946106819aa49f1d7422f8528a49b0fbc8de817ea49741e41ab524981aa1282923c5550b3d478e3b785408b3f08742cf91e311ca07c4922c16901e1490e20f92418e120564273523f82be0d528f0c66b23c148f606784a1089a1a6291dc045017948e683591f501e148de8ff91cf0d2d20ce4198934a46b06a43ae83a0a3ef47dc15251a78396469c0785233a1ba4382918c6e30f290b9e1738350a45f057c1ab522b8c0a48aa916c46d093148ae02e90f0a4530a4c1da52278f96154433191a0a44b089c3e585550b3a2384472882d02d2439a8e5c7e92395488e33e86a0a4431814878521f82aa05fa90ec7cd20d5486e0d8853ea43319ac24f52178c1e110a90ac65f0d29484e0d0854f24231d54294520f88da14fa8f1c21d23c54836236909aa383470434b51fd8f9247f42cf51b78eae24f4336827f1206216443c91b70549482e11885790b49482611d92078ae21692902c46d240706ec3b7853e91af42ec499469b9052235a34ac69b0f361a52900c21d0b3947fe10d91faa3fb23844728915121247e28fdc7d720d547e63c0879f0d2d47de3cf83a0a3eb204444651f3845247c63ec91efa0d647b644691bf91ce16822bdc57b237d47ae835829f10ae222a8f4c7d920d5479e021907ca3cb1bd43ca51e38b3e43cc0e551e1819e127a8efc16901e547763ea866b23821a628edc5e90c6d47660cf81caa3af028406151d5833e1f548e9c1cb23a343cc2ce51cf911e243a8e6c23b0b49472e11d91c98ae616928c8c0432321471e4168820a38b03d48e1c16911ca16828e0d1af0b4146fe11885a4a37b209c44651bb83ca16928dcc45f083e40b28dbc1f1074146d602c808aa367031c07951b18b3a46be473890ca35b22c440551ab903a20fa8d4c6052271469e0b4882ea34b230c44c51a38eaa149a8d0c59d233f1e048cec91511c1466e40780f2a3330fcc1ea519787de22344739166a32b226c41e5193809246462f5907ca2a723bc46f507b8ffa237a02dc22720f6167202cc05900b608523fcc7f91079439e87381caa28341ec2cf513383f223ca892c0f10d2e204e409890ea23319ec2565111807e02ec887c01d010d43f62f1917ca1eb02c401750e58cf61a8286fc4a50889434606780f2a19b1f2c2aa859ca197055483850bb91ce1672855c9090d2d220644088eaa11f046c36282f0a0ef035c83b410b808a042a838c58721550cd6121833492831134899493f843a43d2052c40b014924f63e491109277177485d4939806e449249bc76121a124c68a989fa925f45548a0492b8b1e4462494c3d9221d106e200841a9243164c86f4919880243f2485c58921c923a6201908e91bb090486540fb807e03ea23ec40b08f9235601d90cc821b093408642d5848e0b52152c3df05490a1e122828691230894838442b880610aa218c40308610cee1ee833a84d7090c13542678486099a134c24304d10996121826484db090c13642a787be0a9a234c40508d10cde1ee8336873b0f6c1ce42578482095a16ec24705b90b6e12382da85af091c16b43ef87b20fba1f6c3d907d90fae1ec83ea882f100420b44bb880e12ea216c403085910be201842e8867100c21944b7880e12da25cc407097114a62c48528893f163424f45258b12149241cc8911071223e448888e910322444404829912220a2409c891102507e647481f8906323a441848b991d222e2441c8e911a920464748810904f23a4413401191060042424c88310912026441880890cf220c43347f991ba1fe246dc8dd11b524264858908916f242c45b48579216215a435c92110d5232649088c8915324844544915926224ba469c93111a522be49888ae90f724c443d4869926221a242ac93110a923be49c88ee8ffb24e43fe48d192722342462c939118922c649c88b090f324e443c486d927221b2480c9011229236648088d890ef240443b48ad923222b233ac92b0ce921d6495887491db24a447647ef92521fba45ec92911791e964a087a491ff24ec3d248f3927e1e92478c93d0f4923be49b87a48ceb23fc33a45b591de16d2476c8ed0b6920fe47985b4907b23c42da41f9907a07e241dc83b03f120e641f81f8906b20e40fc47fd906a07e2008c7fd00211fe63fc80108fe71fcc00847ef8fde00421cdc3db07350e7e1ed839e87430f6c1d045278b12149a270c58b09c113962c584e489c7162c27144e78b16139a24ec58d093912862c684a088d7101423544bd880e12f22cec5870b3916662c385988b37161c2cd5175849a45d28b3c22922cd427e2c8909ea273092c89c5149849a452212dc24904b5167e113859ea0bb1f6482e50f7881643da87cc40b21f144063629100a1c3102c87050af880242ba86ac3db21a90976124825ca1df102c87750dd8b224372839c56f20e542162f5908485730f9c15c44af8b2a12ba147c24d051d0a4e12682928523093414845398b2214e2242c40b090911fe205847e8953)) (q (ReplayFast.packedGroup 6 0x12ec25e90ad025a1b5c36c870502aa1d542a781a1042e1f1c39590a5124a014444181f90fde025c2944d1181d600e46888d749b3703ac1678d95007235d46cd8de5062a36dc688c257108e201c6eb80fd1a21375e028817900ed365617a83091b351a6e1f183e506324b0a189c3e307ca375c01e869b20ce4e0496186a305ea0c4c46e88451202384c6e08d178e461b5a34dcd391bae00f42008d750bf21b141218d9511ba210442388451036226c4808d17215e24e46ff88bd020e1a9c856812d11da12ec25e86d70db2085c0aa84630eaa153448587230d3605fa68bcd1726b2363a68bc03d11ba211c44d881b1c3e386c0808401025e42dc49c81bf090e345a70fc8471136206c2008d750bf20f8c1f28107025e42dc49c81bf090e387c1798d17802e009405e80fd1a2d387e35186bb267936561f183e507ce0bd418482eb05da00942e486bb052e365414c8e1ea67b10046ba8243108223b43218e1e9aeb1efc3d78d7526794e7603d912f0c3936266c482991bc14e6e2fb861ca733041c096539784ae495c20b539583c2030a9c9c7410c61386e1f183e50d8a0bcc35d8e1aa72343fc20c538f860a095a9c6c80702de01da9c5c037083243fc03d5389899214fa451c7f711454e1e01b889d112a202447b807d06ce44a29c2c01304bd4d9e1489367051d4e0e1f383e105854e061f183e5021e0bca9bfc15525e2428e851817ca6734ce45e3537d80a601f29bdc03902f24c829bcc5c90df94d1e47b9346a6ef195c4765375807a4a4e9498256a6e7014c0bc807c9b370f8c1f28de526aa366a9b8d2750c394dae32188ec9aeb4dac6ba51bfa37e21c293bc5db24ee23729b7c5e505fe095a9b6c58d01aa07e29a7c10505fa4d3a9b5c3e507ce17ea9b4c039060605e49a753678b82007413d53658ee61b62215c5f708554d8e02f8442a6c30264322846aa6bf07941f183e10f260f429aec1bf26b94cf61f383e126791b161f183e50237046c36282f2a6bb1dcc1e8535b8bda097a9acc3e307ce4d429abc12d22e61b5a9aac6bb05d94d4e3a28390a6a3027c147534f825a206446e534d889a17dc9a5c05308614d2601c812d1032095a9a3c4490bee44a2981c03d26052d062748455167f180c2214b3d967e2cf42a38b40a6874d0c12b534592021b5a9a1c6d726832404422533f85da0bac2dd801720f94cf635082c4a677203c9865339963e0d8c5e4489f8086227a99bc66d0d2d4cd61ed875711dd49ee361927aa6671d5c3c053319dbe3ff41848f3ca65f08640e5532d8fd24732995c6e30dea449a994c7050e4949f606a927ca64f230c2da53258ef624cc4738598a58f235c3bd48b7844e033c96385a08f37033c46588c5116e237c250879b26194c8e01a85e5060a4c8603e931fa18e095a98ec051006e01f487f8414a133085408a9098a6371c140aa87d1044605f440f8827118a2494273872b26331074960c61108b506ae0dd876f0a79035e3e592c0810b035c06c802e810706b40d58085010600ba2bbc7df0aed47d68fa83eea62f067c98ac757073d4c4e11e892aa6231c5c1ac530f8a8a117c81d5295844e4a52986c2270b414c2e384815906754c2613f926ca60f15540e5530582aa1c1427253038bce1062980c72b0f421a42170d079005e0b841aa52ff843a06842a491d2a157087485552ef86ce4bba671c36702a61c1c19d4ce199c633dc3318ce0a5fb186c62652fb8c36315a97cc65f0f094bde0b584f29637151c58d52f58eaa4682979c22302fd4bc63828726a5df054c97641158232045410a4bad8aa2154c2a28bac96c319845b052ed8fa246261119188a5d70e140cd52e984421f341b483eea5cf1f343aa854b24cd4b961f181af04294b8e2b185a4a5c306c4239853ea54f0a4c33f92a6a5bf1a1c07384aca3d308a48f450ab833e1d742a483a1256a072a31dc5570cba1f2410e90cd2156468231cc6390b6e18ea873c219102220c487352dd819e4b6e10c924521994a463ea822725214b6609b8145005d20ee41d80f0a5af089c8e180f2a5ab00fc05d507b8b0e055483d85a0a5a7014413552d180ea05fa967c64d05294b36092821703914b2e3aa8780a593058c1a852c7893e4b1645b88e4a587043c17552c18b3a46743bf4c65819e033463252bf898e136a8d0c7cb23414af6206840b0a75445e13f9116a1eb05740ad80b921e911d623a81b90a7d4aee23692baa38f471c0e2525f8f920864892c65f224922d692f88b4917720e445d52bb8f4e1eac95cc53f040e214295bc83303954ad6418887ea3fb197c8fe50ab91ca1e7c85552b3808a02ea958c6a311d94abe47b8894a55b151c8b3526b846249aa955c059010d4aa6411888907dd4a9e3278850a54b182c22152a3847a1fb490343f184520fc2950c23b23931f7c8e4529f8bda0982859d08304c2005485951ef844e47ba2bbc5770b494a7646988e0a53708c43f491baa53308c42bc926aa52f41ac0e5883111194a5606780f0a527495c20c52918cd6033c892528f88ba426a946c8c511be16820b2c0b302c94a2e0d581ad005d4a2610a8349057120ee0b4883aa50f234c45952858faa089c2d09283819a491692288e4a5031f3491c43f18fb20fc293fc45f24fb19cc24f527b8d7e1f0a152c673054949e6024907c87e347b41f852778c3e49d647b8842a4e7) (ReplayFast.packedGroup 6 0x4ef29fbc58f0b2a320c26985491af94fd62fc85f7258635bc02e93f3807e02329f8cd0b22e617dc9618def27de37a49f581070b4e05bc096873b11324ed49df8418a7df063c9f353eb80764ed2685c5f90bee35ac9f58de91a1635bc10887bb06aa17c489c93eb1bd217dc2fc8d6b1a16367c08293e927db169c36293b49a1717e42d385f10b2616548b7843d258635a46858447020a05e48a593b4a7d717e42fb85a70be2047c9ea93bd27ce05bc0c793e9006a095c42388071bda164c2ca843d220e111c025807ca7d3164c2ca8d1522de342a9f3c4d70c22047c9ea93bd0bf217dc6b585a70b5a1eb42c785930f7637c43a787230a2e111c9da803d22f935ae2c985951b7645bc6b553e584d24f8e83f8800a77b164c2ca93bca7c3027c14953c383c24f0a862c5930b2a43129efc0fd010d4f7626b8d3c914f2024453532180a24c829edc33d05d94f662c88595014212128a0c22722814dae12285d526d54f5e0f083d4a7ab21cc69e53d386d24f46954817ca253011c9ad4d8da55e44a26b3cd8d22de359a368c7790da14f3e26b8de6a79b135c6f853cb8d4e1b5a9e4d2af08314f1e2278918a78b17e40288268a70f113c9c34873809221ca9e1c3f306460f529e0c3331ad94efe22784491bda4b0c68d53bd8bf217dc6a5916f1aa9465e11487d9232d4eee1f982cca773066428b4de98b2616542fc85f71a4e45bc69b4d718b2616542fc85f71ae245bc6f448bb9176127a961c5930b2a4b0a9dbc0cf25ad4ed62c985950bf217dc9d9cd6d22de37429d8c41d08b54ebe02e808c9be3164c2ca8d8122de37d2088c5930b2204426bec5930b2a17e42fb8d7d22de37c26f2c51b1bc90c7e35d810f063e0bc289dc01722754eb639293ab923e23c29d4c49721f110be02b85fd085d2d4e3538b5321594e9e22d85169187088c3e8859d1183455c39548ad80aa1fba41ac8c9106911ae0aa82230f96462c2ce40038916190446088c3115a2264235800308354e9602f9106a74701443f753a18fee22629cfc5c9098d4e0667f889ca6bf16442ca80ab0c9e12129aec6bb05e14cfe00e80ba81a7034406987eea67b49943be52f787460f3259ec58f0b222cf28b9c5930b22440266ec5930b22165421e843f0b8200742424b5987460f2a1c9c10f06b20e4a5a9d1730db12c4e5898cdd16a615545ac4cdd8a92153c5af42a581aa0a9266dc5930b22336c2a38cdca587115c8625297a23e04a28d7d1af0d31499e3eb83eca4b308a43ec87550a8e24a490bd2650efd044608884c6a2031034880510b8612095a862c05f087d421e2ab82190f92496494b4e3b8e0a05543e9836f07de222441188c9123e05fc712c4e7089a1caa711c7cd0eaa499a58dc069242d2c4e5898b1b1629384e3ee90c49bff04143548301025a442c16d4dcba55e18726e3c05704d136ce15490f09b5f36bc17f83011c4536be71283091c7536b630184409b530e8c8964da3917a20526cac7b90d41364e1f983cc9b131d8c29c4d838c9e120a0cbc197031208526a0c5f7089a014c2174d39867a09e2696c5f925a51ffe3ff883e9a5317dc226861e8fe7421c3f94cff903a04b23dbc71925ed0c4e8d290b684cf34746ad83131a72099c696832f0bce00f41f183e11a8e211c40d889b216e36543db83e30f5e0f846a08795079e06fc09781051b5a123c6d74267a6b234a42f3803d1a8e211c44d90b704ce4d7c6a04267807a351c423881b26b20f8c1f082671b0606fc67f83ca9b0704bc08384cb1b51351e2f3803d04ad099e08285e7007a35d44208847220a22f440d889b025e42dc6a3833304ce0b626a3c4cb09a6371c6e5854d1bc9099e35981051aea099c16a84cb04fe364a69ccd5b062634e26a1cddd0e4d34e669c8d891a5a368c70981050d5237fa696cd471a5a0c246d94d299a52350c17e8dae9a53360c14c8d289b070bf414c8d829a8335042478d429b130c941f183e507c20f34375838e9a3b356c9ac8d88909b1794354825705b2441442042679a3a210412b85a90b4e0b6442682669a3b41fc8828d1c9bff00e42f28dff04ad429610d87d3252d387e07e84570111386e10d92969bff0f8c1f08847108a206c480812f26ba1b626a3c2ff05fa351a6f2c1090d6612f26f0d36d11e53776447892690cf0b6c433883e9b8308841f74db78fa61c9c493888f07dd366e3e983ee9b2b07941e54d1f8ffe227268ec2671a2316b416c4cff8df20f42189c3131ab60f8c1f28317267d1b160bc86c4992b41fc13446c5889e452a189c3130bce17846f0431386264e0a352c017004a02fa34dc01d017d0f5e00b802501790c4e34d8d391aea0c4c0758cff007a1a6c1818257108e211440d88071202375c1eb8d75007a03ac1818257108e201c6eb889b103642dc2438303007a03f436283e307ca347468f81070d7604bc17981bf002e009406143d78d8a03f468e81070d4e42b409686d702ee1b2436282cf07c60f941f0836706de32540cf84db0a86072c4158879073e4c5c35286d8862733fc34d8313007a1b1469c8dc11a2237fc1848257108222f408383d70d4e162c25d4d119a22384a1ebc30907ad34ce3a683949a230f8c1f286bb062a0bb267fc69b06261b141678cff1bba34cc01c8d952706366c68883d784ae1a9c08384071aea090c1eb8841108e211445e881b1202))) (q (q (ReplayFast.packedGroup 6 0x18043e14db38c0a36ca9fec56927f950063838338a7ff158c93553fd897e4fee0d8853ca7f31ee43d986c722b54fde2428498a7eb17142de8630a7e3019c21f53ed8c8e12129f5c60708814fa60318214a7cf08b406c82149cf739ec9f393cd089a40629f3d3bd1cf939ee9f393bd1cf54f9e9e690089fbb17e41344fd39fa60bf41848fda9fa73c2417f8ed89df73f4c17f82fd1df53f4e76b83091fa53c467888fdd06123b6a788c2ff05fa3c429e6c44f089640c29dece9908923a229dad27b05e14ece2ca80dd04294aee110817c932715242ce49919322264c2e8523d8cd6033c446888b102222e4484923d01e5157e33f85d083f7157c23692bb0b4a07ec0ff853f0f6621429d3c65f0f921a5a296c0a90a5a120a9d2c09f05294dce3d587b30f294a4e0d081caa51b08740e441cb843a072a8f3c21b23b137f63e892f088c3100c3f888ed08c235026cbcdfd26be365a8bec6a905b144e62c78591199a2e6c2aa8cd0a20f1f44111928d2609429e18483011a9d37a622491869b570c541774d7d820e04146d546b98b26164435c84c69af71aec37e4d718072429c12b45b18b62376a6b7c1e1228d359e97888c5123517d60cc8cfc8b630cdc22485d9099617d49ee803b0832227442485b122523584680c30304ad16c619b85f527ba00ec22485d9083222744248d79099637243a291291ac2095c17a82fd0b6236aa2fad3dd1a0244a42fa8337089203442ec803b0832225447b861f0e3a22744248d791ac6095c18182fd1b9a16c46d84d01a7ba0bd419b84490bb235e420e8611020e452c0b78d010e42116a680c58f0b261bcc28b4721807e1c82490c8ed0c7a4f6241ac7d125fd17d630885f509ae34f401d83370892176420c889d103a1d146bc841d106a24840b78cfd864a4242490c337007611242ec8419113a21c6404937c906b021c89484d71a7a041c3a28d09106a05bc68582f505fa16c46864835810e1d142c78593274d021e01f80868e4301749ef45f5a2520cdc22485d91af2135c69e803b083222744248d5f04ae0c0c17e82991b32361c1d1809f05520a3a2f8c025002e02ea2d8c33d0b5f0fcc1c7451d80664dca19bc5930b2a35e48b78dec863b164c2ca93b282eb0cf41c741738bb60c0c9b4800b26f505c60f092b2825300fc07e808a810f017407e8199010d03462f885f90bee034409493e9274a05d49ea8d3d277a05cc0b882ff279905ce2f885f90bee04a49f493a502ea34f418e8d6b02e64f3218ed3a527cd05d62fc85f702524fa406882f50be235bc18e93bd23ce227c2dd8df1060e0c046b5817502e10c7617e830302e235ec6b541759ade0cf4177801f1a7104a606882f50bee17e419b81291be205d49ea8d3d277a064402282ff02e205de08781e1029905d62fb85f9025237c419b80d105ea17c41848301277a05c40ba8013210505d68838d391add05c62c9859502ed04a62fb85f9276a113c01b8cfd0bea169c2d685af0b62164c2c2859509ae37a426984cb083235f418e8893020e22f425d84bd0a3614746b8935f025205d40b884e7119e20e402687ef012a359a094c5f90bee132c18e84d31afa16b426b8de9020e4ed422780370b4e106444988bd097a147425d889d1012207467e85f50b0a04a4040807d0432013c026883509cd0cde2fb85f91ad605cc6f893dd0bee17e46b581731be2034417a8303253e4ef20b9c0d1060a0c1c9f540d1a76a4fb401d85f70bf205cc1ad8cfd0bea169c2d685af0b6217c42c985850b2a0cdc6f893bf0832224c44e88bd103a1c848b791072586012c9f488711ad245cc18a831d020e12f425d914b025e1fbc0d0815509ce05d49fb80d110691c869f6803b0b4e05cc2fb85f9066e37c49df8419112644141ad85f50b5a17c46b7872122724fa44388d9f0d760c54177801f04f121c601d8419112622f4882810522960b640b8833b10e2132c466831d09ce12ea390c331067a367c08282d8866f4fb401d85f70bf205cc2f885930b2a4a4c9de8337088e113c21e93e91ade066402193ae866f4fb401d9293277a17dc2fc81730bea17cc2d385ad0be245f43908337124235ba19bc03b0832226448086d922fa0d6c67e85930b0a16548b78d0111e221bc9f78d9f066e0c4419e8bc6a7df00ec20c8893220a041416c8ce3229534062c8875506422f4a67ec5930b2a34048b78cfca527169c94953ed8bee17e42d393d51a7a4ef426b803d1be24a4e94985a70b5a18549a15341a682095a9f5d3d527794f9e6b78d7b80ba34e2685c03902591fd644b88fd0cc905de6cf916f1ad105ce2fc85f71ad6342c8b9817327d205dc18e810727d90c762c985951af645bc6f74177a7ba17e42fb8d6b0f5a1eec3088df10e9e1c8c5ec81771a7a051c9f341778bf217dc6b58df10e461eb43dd86110e9e05cc9f4858f0b26047c0198179227e145c9f6844700161fd403e41738bf217dc6b585a70b5a1eb42c785930f7618449f78de927d64fc40b98df10e9e1c8c28b844722fa4ed20b9d3f11a1645cc2fb92c31bde4fbc6f493eb020e17e46b585a70b5a4ed40b98841108e22f440d889b097a04bc85b854d09a635f20b9d1730bee4b0c6f793eb020e34042fa85a70b5a16bc2d8858527ea111c20c914b112622740bb8173117a207425e84bb025e139c0d088cf1072034c9fb831d04ae) (ReplayFast.packedGroup 6 0xe6e10e819f299a22041cd5429808e02428dfc22329e2238c48f87d102a646fca1492eeaa1315a4a8446c78dca1b1aa3cc1530e0e51e2a9ac98706ce28b2a99c54309b554be20f952f0b4154c62ff8634aa5f4b14924552d80421102a95c135033554a61b59196a9530494a544e2582aa1c1411087d31252493444488c9123e3892a54c21707de22244468823106252a2a93c36917b14db60cf936caa4b0d541a9816721e1548e2be879485d31ecc3dc82e92a3b54741ac552186de4ba43678d42aa2b1f1ca8a551f823e071aa8ac21d2a291a262e58688aa3b08141da44c3898611b429c486580f6201c432551b808a0532747c6f91d1d5466125824f06a5545e32493e0a95352a40be55158aaa1b3c895d12b0b39544e0ce8540aa2317fc319455f8d06157aa87ce4502f23ae2291c523093d543600d80290185542e1b493d0aa13130c9fd492b8ae224aa9e8c221024a4f42a14d429287d541e009801d1eb7075c061479986ca50fa396cf5b08963d42394c72d0f321ca2a81c7cb2a0554160748214aa0715442cc512b91c6238448f89150e4e1e748955501843a54029a6d34d0b3554062cd88e129ff20b4949528781460a4a855c27f2155493e927928724fd22d606a8159116920ce41981c8a9fb21ec41b439d8eae0e72a7dc36f125153e603693b091af235c99954e5923e2454a72545b86de516aa72c6cf29c922d620f8709116953de28b84bf0f6d53d648a92ca8adf15bc90d50a3a1461c9aa79c3a3052153c63e885a0a9df0b7c85854ed9f6a113c7d754eb82d60d6275acefb1d6a11346d754e982b213921c3c7ab0f720e1c3a75429a852462aa73c3810e9d3cd6111821f15a53c463e88c529df73c4477d8f351ee1520e7e98f6b1d720c04799534da1e6072a453c053269a229c03d4daf9b5e520aa72c77d0f3a1c9aa19c61b2865538e092817c9e6b0c041848f34a9c30eec1e282f0916b22d425054df845a4ecaa6ec555232d4bb639192eca85f088ca1754db823e136aa6cc15529a553562a994d4a9af054ca0054d5843a4762a69c41f29a31c14273491d922a2472a67c223237d53363ea85a09df73c4475e4eb59df63ad28e3c217238e05f2a65c1f5094146fe8df8ce2a993113c2268f46a98f39147a5844f1ecd531609281cca63f4c7c03b54c3807a42daa60c053289a4e6aa58d4b11d3552fe38383670e5550be3ea942f0b4152f608b8214a977037404e80a1276651f425444338bfa10caa5cc48b083552de08384baa96b05ac1ab54b3837e0f52806ce9b201a414a96bc7d125ad52c680d844b2065371e2fe8dc6a95f3f8c73894ad88963faa764cfaf1f62112c72c4ec19d820bfc76454ab822e51ea95bc21b125139ae0d092b7259538d63a686389b5f09446d78e3505fa39aa0e7c3a3065d07360e681e7039d52a60f781c8a94f0e8c1e854a58a2e132427954a383ca0f52a50cc0f06ca2fb2a4fc7d3249952760328278a49b0884926549b86023ab2798d2a30a2d3ad67ae8eb506023cc2a34c09d28d152660f28498a92f126405f5495a74a0ee404854938fa22302a48c65f0cc2331aa47c56b0f2952360dd83b4a91701a487850ffa1fe0202a44c65f0cc230c2a43c051287552162fc93c51097212c30e54839b5e393aa40c2212897512c1f754619c8a51847a5544b9bba1caa747c7b30f56512a742ce8f1d4e1124742547f837606c41e9547d80ce13b4221547b874a0bc2a3cc82310de247ca3c5429806650a2a3cd40102fa0c0439353e58bfa4f9403d54778f8e1b3c3935475802a007404654738e0e054c89954718fa251be11185a0a67f004c99f546d9ed60bec7994f3b9e723cec71e4f1586023c52a35c01328c551a60ea80baa8cf122c48c5447808a511aa32c75511dd513e114944ea8c702740ea80c2a8c3112c7ab4f3b88963ceaa19c7cf2865517e0698910a8bb0ea414a545b8442513a8c5d18b0b41516620f84e6a8af05f40f781c4a8ab043c177545383ca0302a28c57d0b020302806c44d089e4032a27c7d923db47b482e544da25e01eaa25c5730f2951263679004a2a71d748a9544783c2053401280baa88b01449c55443822a131aa20c54b08be410a460c8c10b4150fe383872aa87b50f47a7848d1e9150f6245848f1ec150ee01b807b287343fc48c5437a2ae1682a1ac49721dd4eae9d5872aa8671c1c348872b2863247c483542f91ca2424348542d813e02faa15c11305dd50a602893c5284f4f8c03d5425807e02faa11cc2d0cc63152a10c6a9020a0b6aa0fcdcb082d347e68f93c4a83b04148be541b92361c9a9e6c01d052541de10390768d8b1764362507b844641ea8e2c21f2389345e2eb8d168da31774368484d85fe213297ac54725e94d3e01c934ea6f70c0c9bd52f98f924be2983c21d260d46ee11891ba814b0f9c05253bda79a4ef24c9c21d13254a4e2a49292a83303f496a4d01807234026f4c5d91bd1384e1f18e12a6db0f7c9b652eb846a4baa93fc0d524fd493e0d4924ea3cb15f48f2540d844a49ca971c5e728194b8611892e28adb15b4970541784364872a0ac21d2199483e2b6920e9273100449c492b847224aaa09c04310bd504608f93d4a81f037488c50738b2241caa06c03d082d502e2fb85f91f2550261e683d5280f06bc1da53c78bb24f1aa02c5e90e8211648ae54038bfe)) (q (ReplayFast.packedGroup 6 0xdbc5934f4d9e820a647d64f498bb6113402984a29e8f0c541ac4f27965230141b18be29e4b30bc602836517c53c76607919718993c66274811c9c9f393c8fd4eb7981a2fac1b28c4e9d1f08a410e8b6a9cb7113c22590389c77088471d4e5789f210f2727d1cf2b35391e02894269c8741d48af4685820e178c8a540998bc63dc203cc68500f203e407f80989c732ca4617836f1809026637c87b30f721efc3de912108b619ec3d583c90f2a0efc04c4079aa4601e271bc5df0bb23dba5cac5db0bc2179c81346098c1243c203cc6850a1201e4a8883c92a960f14342845b058a1a1c74746f78c120ac4878462d806e43f203cc7ab0f661bdc3ca83c5058a1a1c07f80f9077e0f24342807921b2116c04cce8f0f7e1ef400e801f00ce552c10a856b037901e63d587b30dee1e5426a868524da115431685b90f561ecc37b8795078a0b143439435054203fcad480f9077e4e942dd85d3088e1dcc17a80eb0a1613245ca833100f238b472b8e4d1c7e391c71b8e4080f3115431685d3088e0bd403c8f1d01323afc75b94671d6502662e984470066106401984550ba644348428f191e923d347928f471e4e090c028840501321a9c08395a080f30bd4ad28ec3006a0bd4ad28f790832224c44c9105120201e271bce371c72390c7278f2708021a9c08385fd00ae00ec12180990ff1395e01c8e57083222644808e5b0db21a9c74a4e5b9cb60a647544f1d9126226483f89011e3a01447ae826c972b0e545ca4f5d8b5a17f436c8f5c9e3b3c745a18f2080f300d417a95a500f205e47bb830f072a0cc47ba4f779f120a647bb4f759f020a647ba941d1ef93e067d091271f01395e74182991cad01e6ad28f790832452c44e800b101201e27bccf9105323de2893c6a90db13a3e27b938896871a9c36c490f8aa61b9610e934c8d0b548c3df87b30f7a1eac3dc868522420b0448783bf07922d24a8686e50f2a3a3c2a183210e9e2d0a372c6f70dc93a3e34287b30f721efc3de9121079254345a487ab0f2a3a3caca830f0bde4fe2747c68505821ecc48783c9077e1eac3ca8543168730846018b6d23822fd2372c6e522b5243e342867b0f661ee43df87bd22420f24aa593eb1cf51b1ea508c528d0b3a3c07f80f90f661eac33383c5058a1a1434386f907921e542a195a709921b1c28686391cf6243a363c7ab0f661e542a1950d16920b1415683bf0cce1ee45a186c70e9e43648f3890e9687199c31c8e7b1685243e60a8c1f0cc2243a363c30f0e9a0c8436385ef224d56be1ca830f29d556b67f18e71089e3fe2ad5cc03289e3072ad4c2b1078a0b12487cc03183e566c486890f11ce223c8b391ff183a15ec5b655a78f7e1ef4a3e93eb2a0e0852a76d4ed1cb1569602884a2ab470144864c5e1094700d48648256818b128c06250ff923200dc87f55a18bfa1fe27cac05300a23e52abac03b21f955be2ef914aaadb178412b4fa78bbe40aa71ece55053238f279ccfa705323ce27c9c05300a23e4aa91c7b30f56326e37c95229687326c5a1526d8dee17ba5cad26d065d20ce4198b94aacb0874aba51e79d9252c414c9460a3831f4c0cf8e1a99471f548e04b95aaca2e52650c70528952d2600c802701852d0e5a48ca1193e2d0c65187d10446470633091c0a35f533430d91ae9977186c34c4c9baada223441890db173a479c64d4b49969232943308cbaaadb20ccab687d320d554d6a9a956ea51b06842a4928cab3f152486d46c78f661ee436355738fae0fbaa9ad57306de54d2acec105109901ce039817eab371f5c34b559986a605b25a4cb49197632dc11195978faa4702acac7ab0f721bb6376874eab27473c8fd5591815e02d483c556d906647a48fd8cf4962b1c142704833aaca088410d8b148983130428b478190661e02936d56d05e52206a0a888124d955beab7899aa86f1f44a1b8dfca80350040f7839eab1f159c3ca558d9bba51daac5c1a120f5562684787b6ab0f015c13551338b161c1489955718fa655c2ac2c6cf0f8e08941b589292b07377497855818a8e2e4aabfc2290b4123063e88705118155f60ee823ea06b407481a844b1d3904fe09f9134aaf71c1c1b2944a8867015c2195579807e0222abbc2272925515e10b812528ad48c63d987ab246155d60cf934caae754d41b28982aae31f1c65c556f94be0d8c51e547b8f7e1ef43dc8359042a55b4a3d48d78aaa235aab6c7bf0f7a044ca5e468988121a229c4c607088915069c48540aad71aec177468988161a24ab4c0dd095132d63e887d31969512e3e9944a81b3036403554818fa65202ab3c36d2a295596114821d04462c42ab1c607087941868228489204d32ce5cc85491965287650e906117b20dbc4c04a1d943a297c1b68986972b2d1c10b8b94a7a305549e855618dea4dcaaafc5df28751a262e28688aabb191c240555b813a026c10a5559822e0e94175555780c61102a65c705083e532c273555589621392aa9c649052555460538214aa5741d4a95802eaa9f0c5c1da554d83a2030aaa5c013003a030a9fcc4d309924fe2aa4c2070769551e2b28538aa8b15442ce554386de154c8cb55418aea4cb2712c36f1c4954fe00e8440a2a7161c8a98992a2571b3c3e8912aa60f15240d09070a3a315548e89306aa7b50c4394553b8c920a42a9cc45f207d54de32f86611901) (q (ReplayFast.packedGroup 6 0x182c38c9362acc3067c2a991d2acbf15145e9565d8aaa08748d0559b8fb6566ab19c53109b538fe71f9632acb70da41af8bdeacb3054c1b392f2acaf58a46225655a9ba2ad2a82d55b2a09594e1b68bc8a6f316e49bc4e3789163fc25cac30326e911ee070847a8dd32e5471b8f530baa3d4236ec6dd0dd21742b28cc5306da2f5ab27c5f91b9559363278498ac970784a8d5649888a170424256478e220d62b22c03b082d590e35482daac8317642fc941e88f711ec42853758bce4dd2b1fc67b271158f606e95eeac7719842a98696ac73089ca78563782be5272b1ac6a905f6217a8c2d185000953ae38c94ea9b1b113c6c693c6ac673bcc7aa5631846a5282b17c64b0a56120a149c0ab0c9e0a4ab16c39907a14dde2ee86a726ee2d0ab15c711070550ce1b39432ac53153c73556278cf610ec2565589ab1242c2b12c6eb0f29588e44e90b6ac43170c2dd8636ac3f49ec17953578d4e041c9ab41b5836a131429d54bb855e43c2255c4f1088907ae1d282f281eb08ec05084ab0f7e1a0ca5d40ef81de07ac07a549b8f9e2224445891f1212526c395561d87ba054c41c561b8f9a06842a78e1aa53b151422f85298b3a4a7429452afa55e24e2b0cc663053d585e1478291004a583ab0ac5d92c27113c9c550bb8faa42eaaa8c28f01465542b08c37924d9495610c9254ac1f17042e482f12a492d3e5e6836d185d29462ba9312931b294c528802e931726344c5802e96772ceca938b4e96770dac1b78b3aa553088495455d38212574a426c10910993f3e2e385bf0c613bce1288e3f1f9e0bf477940998bb20262b06c5c10b7218cab05c5c50b7a18cab04c5c70b7e18caad4c24d2b5152f61f28163297a581e38883548fe71fcc1344d1d9a3a1efc3d783e707c20b1486c86a0ac0b17e430e56038e82476ab00c221044a2acaae2c7d12b8957fe33988b4abfb104c8bc8d1690bf17e4199861f11ea41fc882826b00160b62024c04910bd4d062f29341168553963e6836b12522224a728886a8031a9c25e486d96662de40928bd685a30d8416887070eae21b448d947690db21b443c9400abf7155410e80d6918f234c46346df8dde1b7c2e851d3843a474aafac603087906e60dc95f4abbb00fcaee4935926a1df2932c77f24ca366aaf8d5f1095957e63b385d108ee14fa49ac935111e41aaafbc5e90d4157d60da802eaa8f11ccaa355f3894e12a43dc95f1841a13ca8f1c1bb23c51d9e3b3876b0ba157be33d8850abdb037425647138c021c4c2e855eb8552475aaf4c0470175579e1838d16abcb19ecaf1c7e30d41578605090b8894b1294aab4ce788ae01040c78088999316342c585871992140c67355df861255b225bc6a70b12162c25b55db8b12161caed55dd814200ba8d2c5890b161a9c8d2841aabb71de42ac51a5a34a12daaecc09b01422142215c58d0b1610aaaebd1a5097316242c58107097157560f1910caba71acc16c53878bf2014444993872ba341fc96942a781aa0a9aae7c04300ba022aae6c5612625572e1f287110f85360e0558d829c8301a472055c98c5218942e854c98e1e1d3a82fc7e90cf616940ff84ac9d67006401380be84f7417c13d4e3f9d660c2417f8ed48e5b38fca64872ca59f2b1c03a8b1e9c83183c2204e3f9c9638fc2248e409e5f0eac9674eb39d660c0479755c78b8216e431b4f01a4f60bb2360cf0d1de2122478046bd8d821af43e146b78c0a09e235ac6b70d6a1f0aac1c2250fa6560c1f744c38ece130aae2c88d2b87239c98655c18e1a1c2c2e855bf87de07d4444882325a147d611291f4ab7b1c143954383870648ba8fad1f501e553460aa94d0aa7b039c343953d21354b4610f92d0ab771f5498655b98fb61e52adbc7cf261a238c472891f12121c94a4dc7a10d313c8e1b7905c8103526c791407f8102000403f55b5887a558c09ec60b0f8504ce09e813307ce45b410a81ad24c556ce30d8bd6ab53092c15c553da25a0ae242dc61b2a7a216a938d27106b1018e031843ea4fb0894835523d8c3619b4ad49328997708943eb923d20d5216e3e78cba854f19cc93e885b054d56c633587cf0c361a64483890d119256c2a50c15f03352066a508f04824f00e412b8819024d56c645c94ca9bbb102c24c43ed9bba0fb2a96c5c72a5956a6a188698ab4f017c04555a1843239aa90bc7cd242e4ba2acdc6eb0e9d56563d995718f4e1a823afc6270c561d7a8d7c7cf235d47b63e9822923d9458e08f9162aa4718a4312875eaa13057c1cb54d7854a49f442dc8b910b504c62d88e0a8257179c0839348800b04c4002812a8d23117c33587c90cba152c3aa8691121a220c45c8529296b07c424f54a19dd2112477a548b9972153c658542798a2153c5bb4dd78066375a71bc5e71c6d4fe63e89570996b1f3c65a539786ce535a924c67324914d3601a88dca5131d9ca84456f8ec615ba936c7192969475e307948a8adb1dac2b650998812426245dc58d117511862fb846090cf091c43351cf87ce4a228e0c6870cf60b128dec7d10b3946c633290b5082545ee00b801f0119443624b91d6a10b03f403c50398fb230427d0c17f237a0faa7c8c0a90a6606f27c0c5e7007a4e5a7bec5e3007645ec36d4f79828e457a188c31106b12fe60d0819f17f11a5e3ea91b10d2d3dd66018c2106ca2f827aecc031842) (ReplayFast.packedGroup 6 0x35c1118978aa2b0b044b8546792ee234c54550bba1762432a20c667094d50e606e84aea64b1d5c3aa8a46a4a70f641ef81cb1425493e335866d248b2a14b3c8a12a48715d44d851a18aea26ea88ac5751359432e865857f0b0229fa865c9af0afa26f2543c66d150d29863aa87cd0efd297e1ec83df0396280252ec2bf0115082e10587c2862700f42f3848906263792498c35b22b2296c498485d8bc61aa442e95d294b71c441a94a59a0fe2632456d68d2b75025e04b88ac86e30f741ec837094af0bbc198826a94ab2a8c2a58a96949f033c5278a212cf22802529c0292831293e06680d512be234c5104a0983962822520c9e7083e279251fc5df28cd28b6336866b141659e45394a07acf2285a4eac5430aa215145549697153526aea1c807c931b17f4ac349878f6e2a4a4b2ca3f0f6e2a523d2c9ff138224f44fb457993fe27244e689fb06c254520acc57902b2298401680230052006c20588d30f4a51044c648d38812102cab447a582b229843d28a591167159cb4b47a58f4a295452d815914c2072c503854508be49fc92788b31162290446988df12ca0f044d5496592161e5c4c947a582b22984950857983960b240ac8a610046006c01680290af254e44c645798f4a15e452d8965044e072c503840b081a49cc929880b04fe22c4520927f248515e62bc81590ae629822bcc48702b22984b4b8a59145a5a0452d4383844e03c20acc5790706296c0ac89ab0a86151cb4447a5925a29522bcc38314b61f2c0e58a070af21e944b245798af205644d580b70cc6294a2bcc38314b61f2c0ac89ab222a15e4b388a590a8e4c9488a838314b615e40ac89ab2ce229642a3840d0d92136c0a08987044646822bcc57913a928b6205892d261e29524eaca530706296c2a887cb0b320e0c52d85510f9644548cf47a5819a089c922859c8af30564b43438382b226ac1c185791bb90e0e0ac89ab0aea05644d5856314b2294c2a5926b14ba07b632e904e82b344540e58a0707be27540ac8a5f2d221f1c1c190cb14b607b43d288ff10f64c223d2c5890b1a29640fd8a5483db432c52d81ed042e261c3d284fd14ad1e960f681e92ce6056452f87c70706072c50383df222a5a44206840b1482478c52c858911e223248658a5b29a6140c52741eda22a10342058a4123c629640d0815914be1f1cb4881cb140e0f7c1c185890f4a432c52d81ed107228b452b81552cfd28b6204840d0f6e13f45168153130d59ce206840b1482478c52c854f034244540ac8a5f0f8e5a440e58a0707be0e0c2c488ef1056102452a9569265e259288ac40b081a1d5cb3d50cb8706056452f87c72d22072c50383df081610342c3821d0aaa167446f88e711e64cd4b3d43838396281c204840b0cce19cc2538a5482b307b42828a5b0f96432c52c84f914ae072c50383df260e05540ac8987145a1c448b4838283db072c50384090816033406a81ed12c9432e27c8a570a0a296c2aa87cb13aa072c50383df0812102c20691e30aca290429c92bd033e1ecc10384af14aa035428690cb130d39ae81b8449204527560df950c925b1024205967283db55a452a41cbad4e275488a82bb07a25a9c4ea911505762984b5d8a5d0f9259e452a866b0b1a26ac205840d23c629640d087550a9e197c9658933125a20c40e58e6b14b607b410b88ef130e5a442898a5ead770afc4ea5699ad265a644de5567954e28a454f8aa51332559c4dc56b386da27eab53d1150052006c0619539881651062be8498a22b275415f89d505765acc5308a5d0cbe59e452a840b081a44548f18a59288215fc529865f081654e288aca6114ba1f243358a41016e294c9d39115120a296448a96710a865a9ab59c9d50576102c2b78a592cf2295415f8a5d016e294c3309538ad5315a4b385441881602dca208a52ad430f0c4d049d593aa5a84b5996a8ad730f0c4ea56b7868a09e2b54d6a90b022682b54c9ff0a8659e44f289a1057a0ee44fb89d10f9219acb5496a6ad6b28ac51287c90cbe58a2b59c1bf2d055ac6204840d02a60554b57ca392d5b1edc54756ab94ea58743db8a30ad53444c9d356a78cbe4ccab52c9610f6e25b24b9c97312ce186c4b58023003610248188e7b083e022427d896cad432754b4183c72d415a8eb518aa10faa2a92b51c7cf0fa22a7ab50c5cf0b7a10341e196a10dfa5a3ab50c5bd0036008c2e28409057a1424045969f8c6a5a7673d89dca077122c81d5699ad322a8ab4dc9a70f6e26cab4cc54915395a5e205840d1b115a563359596a4bf033c335925ead275a4c2a78555152d5a4e4db854713695a46204840d0e0e1c1451687b714ad5a3e0f084daad1b23940b49294ad17052c26d5689ace22962b43c57f13555a1694c96838052006c05d56818052006c2bd80bc8ac7158cb38567f8a0e261ab3ec16911ca56eab3cc6872cf159ee52087552487478c52c479b883e1e6c92156798812102c07384aeacef1024205867b095d59d613f9252ace719ec253567183624af2929d29524a60a92b03c2df2c0d1bde1c0871107ca0d541a9821102ce1bdc3e151718e220d4c8b89524acdf067c10e87d11326238c46f88e1123e21e441690d503920be418092f0acdb197434b5663acc630aab35c22b25c959a600b801503b206f2b33c36b289d5996a6e8b6cacc72dbca6e8c30a6c7))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce204840d2d49069610e859d11d6161c204840d20e258740aa8987147901be2aa87cb043a1674470882d2519003e0e380070aaa1f2c10e859d11c220b46a1802d004600a400d800f131601bc4ca81a3834201ce3e5821d23a101be205840d23c615944c284db033e547a007c5550f9608742ce88e1105a06fc2cb840b081a121c8ec898523c626542c181a12a3e136a003c1c70f96350c01680230052006c206800712f2052c26d85430afe15a44c589950eaa003c4c7845f0f96166447088af0929003e4cd85870b9e16f42e585c50812102cb3c897f07be003c27b88d31322255438282270b3a01bc46f400facf225fc1ef899b0b2e161c204840b081a145c3db85991306237c472870702d223bc33384af018e03741c18954800f071c3e58d430b0e1024205840d0446001c4dd814b09b6150c2bf85690b3a29f454d88e311be1d54411886f1162003c54987b709ee28f453780731512068cb3b84af154a199cb3641a3881210343db8a3d02a60f7406381a480e7054c4a9822307fe4a7493f845f03e2068c0d38a17093a127c0e5842108461e841b1833b00e61fca007c2230f96167446f88b10eaa055400787a10f4607cc544929d08be52d20f9c2230b0e59e44698a1712ea03340d2c7fd03520ef4525400f8b2e137428b87cb0b3a238c464875511be161c204840b09ca12cc0078a892cf2285c1ef806fa88223ba007c44705ea117c20590411dfa55d48084007800e208c4719470800f088c0e387cb1a86165c17a83ff0812102c206806f0f6e0694230814b09b6145c2a1857f0ad2111c2ce88e311be247c46880070e021c0c382894f14ea2a3400787290d9a119c979817d006607cc40a873b0fe223b444c846308324d2c80341f3825e42b40d191a2801f102420687b70e0a29d43ce82230f96167447089150e3e198c3bd400784461f2c2ce88e3123e2324204840d0f6e102c39581f3000e003c121824712a2253c4a5815508d65344979812f102a1cec3f888991a8224e422f8fc51f160cf47f041f38f96088c2ce88e3123e1c9c36686cb0e56237c46888c907fe07cc3cf85f308ce4bcc0be80330cde4c1453a8a8d234614940818463235604ba337c0330be6041c85688150fe222f447684bb0cde3504a68446787fe07bc0aa815114ea2a348d192110976118c99341f38f96088c2ce88e3123e1cac39388df11a22324473858703e61aac233817f03ee055433846ab84461f2c2ce88df0b0e05f423581f70ce3519454641f3a60a2a343aa91a303e623ca233c0330d96238c46488e707fe102c08390ad102a1cec3f888bd1132500425d89390eaa534447980531a82374c23387ee88c3088c3e5859708121034ac389b302aa4bcc0be806d023e136c28b85430b3a238c48f92c10e5506961b796a102b101be0378367139901be11187cb0b0e0ffc204840d034a136c2a1859d11c6237c48f806f11a259640bf89a7128e053c0f781f702aa05442bf8569146a28c451b84f30eaa48448d186ff11de118c35587270e5617cc25d86cd264d069608f814b02fa054c4d3406f84461f2c2c382f507fe1034437806f0d5606940a98707272e52fc671817d0e4e091c08285d70bf2014408f8033215a136c40a854320fe4414476859d1fba250c46f8671266906963e5806f0d56232411182f507fe10344d389470296136c2a1857f0ad216745188a3711c222bc0d28107006604bc40a873b103622f444c8917097653446fe95bd0bee37a4366937708c21242355c6ab0d961c9a0d2c2230f96167446f88d10812102c206817d08d6053c0f78a35242213dc279845f145e1ee45198075095e03744b0406f90de232411182f508121034982806f02fa054c4d38a35029613dc7758ef7089628ba037c2230f96161c1ff840d023e00cc26d85430b3a237c475900b020604bc40a9105034a29340d481a71286251c51a87ef09ee01bc51749438e0e4e5cb218726834b0ffc205840d23c615a44d48943134e06949d18ce2a01723442a18033081610348d18a4d23c615a44d49587134e4cd439593972c3a338c15185f3020a0134134812f1036213a526c409081a2a3451b84f7297e29a4226844f2015071e4ce8aa904461f440e385430b3a237c475888f2ce626f42b48a9d28ce26f40d483bd149959ce205840d2ce606840cf8a9d23c62932b39c99d04462aa43e881c70a861674475888f11be519e4ce89651552088c2c3946714323c8c0e5546787be1ff406680d528cd071e4ce8aa91a86103426d811f029651c4470882d038d2596204840d02aa054c4b241c7937a5a041119673038d5a060ce81a1257a2a72b39c9bd0b2e5a6495e819d0389350e4ff967309a6350a507c409081a280c3db8a0eacff102420689e70f6e2732ac3c409081a1c14383969a9a871b24ac387cb0b2e161c204840b081a1554b4989791376478c95e8539044626a40ce8205040e1ec43a887b307b612bc27989b1136605543828de11346072ca7d836f1a8537863398de0ab0f59fc0ac840b081a561c3a887570eaa14e41db8a46acff102c206822922ce035c47088eb0ea21d5448a888f0a725a044ca56738d92134c20596712cfe1264b39567f8f961664b3887cb11c223ac48a888f2cfe088cb5c9681a9f6298454d567face226543aa877eacf70dbcb5c56738a8e154453b5587abf6) (ReplayFast.packedGroup 6 0x6c16080ba881f5acc4e443cf8b7a001c2e786fd081a0794b47400f801e1254529400f892a003c0ac81cb000e173c2de86fd0a0e006c83e850b0ac60fcc23584d5081e102c206916913f648bc3d889c913e614e436783ce892b003c0ac80070b9e16f437e801b20fa05042858563092a0fcc235c1590b9e00b4204963105de11aa24ac5cf0b7a001c37e8141081a136c2bf84948ac716f42e28636892b00a485c446b93923ad44ee440f934215e44f943cf93d626843aa95fa801f0fa400385070816103400791e32d520f3a007c5cf0b7a001c37e840d001e150cb4c814109b5003e86d8aa1144e2a5c24a836b0d9e298448e9476800f001c283800e83931f2c8f7400f801e27fa037c6732a5d003e4f9800709f6051c2de85c50f9601bc11596a913ce27ec4f587050eaa151c285863703922774007840f11be1662207c9dd13ce008c00d88b1118a234c4f28a412996492433589c114ba27da0e4c9dd0f96161c011801b0812102c045895b212e4c344e688df11d60f743cd88ef111e2794333927d095e056410692ea80df2684003814713e601bc8b581c9034627aa0e4c40d09b615543e5821d0b3a237c43c840b23c615941e883f3065e0b3c98b81c9148501be2aa821d0816103436484d301ae1d443aa853913d5003e2048e7a800f001c007806f136e103cb548a96881f003c003806f136e2a8c55087c7132e14642078a9f2cf611ac53c8a550ac65ae41f788870cc653d22b1c221043e54540ac446b800e01bc00789b70afe3772207c00700de2a8424a800f136e2a8c3e3868b081e150c2bf846b14f11256204840d0e0a1c1cb57446b8eaa162432e924f24a623bc479890308d62a14b3c9337142511ae45c888308be52d4908440f800e01bc00789b70296103c54f924f15462a843e39253132e1034b3884db09ee2a5c3648a8f08ce1d5438288f1123e59ec393440f953e493c5518aa10f8e494c204840d14d6186c207857f2ce2136c28b8a970d921edc2c48755275a1c1c51c440f953e2a84535924f1546265c204840d14f21974a1985170f6e28e2037c00f0812102c037840f092a140c9fa84f508d626ec4d689b90c36158c2ae8571136a26bcab486911361158e4dc840b1bba26bc32e906120b511ae28193f509e60ffc204840b081a158c0a5857509b611ac6ee83bd0d924c942c1866f14de25245338a6914c6152c32e86c120b640dc81190592086184c30b8de90966118c8ca466f88ce1aac32e866f204e408c30d854b153519be20486710cdd1aae53e8a75145a186c38293ac8ce3102c2a584891536186c822466fa0b6112481b45839bba158c2048a6d153229ec2a586631cd6416a24ac503001e01bc2078023003610249fa8089092a39ec4d644958aea1252279c7c90f8e2a9225ac97515120334503449f901603b224ac0290036102ca4b446b87b25ae2233c58b0b122a32230c3d907be2822210c409081a3a3428d8e8a881f1024205892d0a06103c230895712ce25ac2b18575253213d44b78969084225b2230c5030fd224b4204840b2a824cb490489b1135a26bc2ae84f5136a46e44d9440f8a0624b42e7802d004616f401485cb0b8a006c204840b081e25e44c4898f09ea158c2ba9299132226544c58421883e117c2a5902e881f03ac496802307fe006c204840b081a022427a8421248626c4540894d14ca5a142b1814b00ea29cc541854b1d263a7c7468e2f1cfe119423184b509661094213803b081e1fe2210c2f50816103421089ad222a158c0a5929914d2136c531845f0a96404c77f8e9302f23fcc9ba83271ec1108620480750842107c744442189ea102c4d985630aea4a645468a7508be152c74941c780ea033c10f815529a6477c465406f801e008c00d8409081610344ce8aa9137a158c0a58575153a136c364850309ea29c454a806f154e24b4aa09299151625dc0448a7f083e01d422f8e8680df1c143e7861b0e4a249449188cd12125364545967921c62862007c007037e01bc55181c7001e29fa037c00700de10844cb8aa114f211ac4b884671426234c54280d50ce61182233c46b12e21f1c204840b081a59e40e58a8508ce16344428887122a0afc54f924f092a2a5c8f185650a72292495e87b1266a08142798705151d12562a7865f259511aeb588409084611843d0924f153e24b454286731426072c1b79481293e1844036807508b629aa233c36f256d11863e382172d62494c204840b081a118454b8565257a14e40ce82050f621d442799133151d11863e382172d62494c204840d0b121d540d081f928e623cc51c87052d59108e06780cd248910860df80290036030c0e3c5711bb901be0df800f890e5432003c40b081a165c6a181c7000e06fc00784870842478c2c184db023e01bc4f54421801e071c0038d430aaa1f2c10e859d11c220b4210811f00de45840e48a468843121c0df8597081a136c2c181c9843a1f2c205840d244e1d44a8991d0801f003c0e380070aaa1f2c10e859d11be21e46a1840b081a068c21081cb02b207245058a7723c64c2452141c98aaa1f2c10e859d11be21e40e48a11076e4c2452341c98aaa1f2c10e859d11c220b4206856509b64af408f819d039110862aa87cb043a1674470882d08161034a6e836f14fa2a6c8f185651496458c26d433b8812103451987b71501)) (q (ReplayFast.packedGroup 6 0x51c4b1c8954861b088c8c5425589ee053605e8409029a095428b960b08b5095600780bd000e54e453a851708b201b4007814d152202f44f985cb0b8a16f42e789910446001c4598a8d0812102ca3892ef11ca05a4129833b2ad212a48d9896c84a751c446f88b1261e117c90c84d3207a07d49769040829b02f44f985cb0b8a003c2de85cf1322088c00388b3151a253c3e883ff0812102c0a69539125a29d45408545261e117c2ce8581205a404446f89b30a2e116426a88d1121640f477e875b0eb217646f485f72329053605e89f30b96171400785bd0b9e264411180070fa2145c0a685430b3a238c48f87d10812116c30894bf2cfd05364598a8d081654e44968a75261e2a0205ec00f000e22cc2e780230b7a172c2e2801b0816141c27a8a8d0a06299c4c880bd239624b44b680892d0a2a0403a8a7508be3a4205ec00f000e141c27a850314ce4fd48e480230036102411d8254801f001c4598409081602f4283800f152e094ca9c892d14f22a1422f902d083e0532129c007017a141c0078a9f249e5a8c92988b3152e1c142c5840b081a142c53593f50c3640f4824851f212905362858a6a801f1f44007930d11d6223c4728169000e22cc0a68253078e0c320a6c22724e6053497f8a1084a7001c05e849d04a61f44007930d11ca05a41138583134912763e8800f261a23940b48227000e22cc2a18581093a159c2bc8583acce072c93989a28af3089ca949273039620d45084567944a54044d2449d8fa24c34475888f078a0c368f48158801f1f440078007116625bc186858125fe255a186c00f000e22cc4b780bd04a6257c18689570a921274a94896308470eec0ac430d801e001c05e825312be599c186430b86b637f2129c40d0df2051c26d414da3d2072a007c00f017a141c4f9400f817a001c129830b001e599c4e441218b02136a007c7d10e0a001c45981cb02b20eec0a683c7024228944d28a1b1402003c8a94121829a1f44382858b084626d44d489a303521d7413f83a110f623fc3338673024226c2211c7d1043a108c24e8a1100de234c541449d8a9259ba211c21d140a01bc4698a4486171f4428588b314d20c2c97f89ac8617142c1298a1f081a05042c084db0d920c2c186c3c702b10c2e114836b286d094e3e888b3081a1be423583c5028e42140ac84db2afe150c2be850b11c6237c46488b1024227844f59501136226b422f94d3083e07d424e41218812102ca1c40bd800e0c3409080bd132e22cc4ca883512f102f6090830d000e00a400d850306164a8405e41c786de527a0bec9b724a625c40d084230ff90486090800704a6208c44481c702fa1f4c6e045638fa60dbc1f744f3906e103e416932e84a7001c09086f902aa0c3420681c702fa4aec08f84db0afa54320bec17d000d071e1b7817d878a05620a6c3db07be2812091c5d7114623a2090c155061a05f400388b3005a006c52f814d134a0484512895f038e289c3e88a4f260d04860be830d003600b40a689a50e0a055410b81c7144e441c3e8894514be001c3b983ff11a62884207856309e650dc46081230242159c35385d7144a1b64a2f9306838f001c20687df0ae6136c28186c9143e071c8e6895e838f071c5109679125a28041298a28861b05f4003846b13020c34003846b0b0213cc2bd8a2689e7055420687d1044650dc8c586c929b511ae2c0840d0df25a2a186c3c7143905f60be897c86172624011801b0812496cb42808927ea39ea0bec15506da1c14003817d02b21f4c9e882210fa60db420683ef27a62224446811f123e239c39386c909b6150c2c0857322ce26da12ac0891cf505f600383c702f9094e3e7923c82fb05541b682f50e0a001c016801b029a11ac2b1817d042e13cc4db417d8e0a0db40aa82f5003600b40a68563081a05f440f8821104e23144168869124a4c14a68857909b61b249bf87290f9e160c186861108120954129830b1032102c9cd88f511f622f444d8de508323b9a2c1c5f70b7a006c17a907d1dda3aec22485d9007a372c20c45798a8615cca6289b68ac710343e88223214605f4364882309b6238c2a191bc89e700a400d968324b6030a235c12513410fb67568ecb05fe3b42003c00713fd0f3e517861b147505460468e7a801f102433686731452503c5104007800e003c1e78159143a05445ec8981044253ec44688e707da289c28184f5143e389451143eda2ce151ca6e8a252d5226920a8c007001e0f3c0ac87cd143a16f400d907d0b9e1bf40a8899b25d22224446882311ce11ac4dd83ed2d522a849568a9a88d700b400d840d037e52a40a6953287db10348d084db09ea047c5498155257505463e6815105ba0fb4a3b42dd8b9e16f42e585c508121034382870713221edc4c141518d9e1f341ff840d25d20884a908889110a53943ce87010e061c1c411886b10f219647d392170a86136c08f92bb061a0c2c0f7815104820a642da83a110c60b721e7c3f30b9e16f400386fd081a006c007802d079e053426d854320fa102c1e991e308d615e4279899b13021b3c8028f1306063dca279c5cf0b7a1bf42b184f28af3173c2de80070dfa103400d800f005a053426d865f0cc629ec2b895668ac7158c51489a5042e5ad22b1c36d289113ce2798bd913762a6c5528217024a1d540d084958cbe1e02235c3cf0052) (q (ReplayFast.packedGroup 6 0x10240368e7b0e9a147c2258fe2892b11347ef408d811a0e2e0148007081239ec3a68e7082fb159c011850f003627dc4e6850112b6125404589dd000e16644be817d13e6160c0ac838b0a251666014815325a2087c412816901e64344063967713c9140600382bf1382142420480070046006c4ee8501011a39ec3a685128a031024a0789e50ce6001c28088b513cd159e003850d0acd160e014944e8acf001c28485668af33ddc78b45678ace2774003850f081227dca0782bf13ca27344e095ff09f2279a2b3c52312f9143e003850f005a12543a6801b00460234204969c8a47277403a895a8a1f27dc0168523000e159c21191692cf2102420687b70a1d159e204840d0f6e0834b3b850f892a44f4014840912fa256c4ee8a410a1d148e0038509081210343db940f13ba290428fc02908123faa289c0291ce1143e03a8e6e89e739bc2248e7488bf112c2278fec852f38f473b417d8a26001a037c97d005b14340034029800e14344be846b02fa0d6c00385cf005a171401482f108be1c4427981cb2a4900a6037868b005227cc11194cd11ca242414b81cb02b212d61e287a480531254014835b096a0564279c22123e227ca037c49500520d6c27984b500de27ca25ac5bd0b8a0fa41608635096901be111840909e60cc424a802902b21f644fb967f13ba503c4f2806f057e2702279c4f3052e0562279c029058227da25ac0070e2217140e581590fce1d3c18d952480531254014449d8fb61bb214bc363139900a6014817d0b96127414b8023003605bc044840913a227744e0827f1d911276011801b02de0224204967903960d8c4f2967f12b6277420f80751d1111ae282800688c30bec42e43ff90ea210a0bec17d06c627340be8369139211ac230817d02de001c1ad82df14b6581c0a783bf081a0f641f4840b23c60e641ff89eb12b627fc3e6849d13e64c1c1de89a0893b001c2de85c50036102428782bf275e5a7a235c00702fa0da44e483bf13fe0724233c50513e511860be836906c61184b3c8467019e2792233c17d06c627340be836306d21184b3c835b08ce27944ad82bf0812001c16f8a5b077e27fc0b7801b08d612549d7969c892b1424003446b93ee19ac00385bd0b8a184431a850f13e6197ca17446782fa0da44e4446186b6118423380c7000e00a42e58409081603340678a01141a581c16f849488cf1184063835b000e00a42e58409081611ac4ae895f2c0e0b7c2338495840a12bc3d9922888d7234c4e0846781aa2792230c4090816280c06680d512c255a451944238e220d5a0bec15907722684206840b23c610240e5815906b6108c1dc83b708be1edc233821708c2049423589eb034205f44b28a1912ee0f7c06687fd105607120bec217000e06842a792cd105620b4470926f02fa1414b58417d800e14140be446b858227fc4f589f70a9e1d540d087c90929118610b840d0816478c20487b708ce001c3888159076e108c3f381cb0b8a28ac5128a0114be288c2a781a102aa11844af82c122d254941ab83a704221a24ae54461819a13ca22fc9cd06be2722210c03713550ffe8b489d105be24c21e7c4e503de468a19dc1a10a9a386a007c00f150e2832186c58d1bc10b762c38409081a41ecb0e969a84ab161c204840d20f65aaa129c2212ae5069611392832c7102f6335866d067659e4507400f8cd619cc50a4007800e003c1298159017a2a840a8c573262502f60078007034a003c0a8897504aa2a2412981cb142e02f44cd821f000e22cc54d89d524fe4b142cd4255801e094c0e58a1702a225d494282dc84a7003c05e899b02a225d410f8255151259e450b8253154224b42818aa514de47ec03a888d10222242129c151001e095425a825285bb24b45524255801e05444ba80cf04aa094c5504255801e05444ba80bd1336001c4598a9b0046006c204840b0ae613d42818a9314de022403a841f08423a1a129c3d907d2003c05e899b000e22cc54d8409081a1f64a279535143a1edc2358a932b1626ea0a8c00f04a62a840a88a1703961f64abf88eb111e02f44cd822320d5094e950800682a3003c05e899b044605448f88158834b54e453e4151801e0f7c4698a8901aa001c1e3800f0b2e02f44cd800711662a6c4dd81a10a92069416096a2817b003c00388b31536141c55080bd0396056450b83c7077626ec8558a4a817b003c28391f31541003e00780bd09f6279a0a6c57d09b502f60a684f70b7a171431b80bd08120534205840d2be6001c12995390d161edc4f987d1001e22cc011801b02a202241ff8e7b11c6237c4c48a69145e2994531891f11620d9c38394cf297e4bbc93f87270bae52120a8c02300361024075815113120c34a384253881210340a687b7017a27cc00780071166102c12a93f52be6117c07587d1116600b401180290036094ca388599132a15242a28979016e262a129c7d10b0e22cc204840b081a238c46f8823061a39ec0368253132a260c16e8999131e0f7430d866b209240f428f88ee84a722cc205840d2cb228dc51d83cf1466412481e82530a3628c42be904c861b237c45888e3123e1f444c48a2f14ca054c1b394bf25de0c3401991bf114e492222fc7d10b0e008c00d840901120ffc4b98e7b11be089c4c48a6d14d211845178a651162054c383866b019e1ff429188ee87ff) (ReplayFast.packedGroup 6 0x25d69af8d2b05323512114c2290e0a1b72234c58f12ea11a461540d587b60354a7e926088d326444ba85911156266c2348975078e0f244ce89a1967632945a2836d18e126762a187b50f5a58924cdc9750b2222ac1e38998932f014419b44699322265c23489751333513c602469b807e1a6c045499788d20fcc6e248ab9862151c6144645803a022a234c35b132e05bc4ba8211040616442ca8141033643e401f850b258603f405f942d012634f46fc8d911bda19144cc82f50792001466d881511564d842348547083e331a4ccc99906060c1c6af929f1c2d26662c9859518f631e420f8c72932326444cbc59112ea152461449958a1618e24c8c97516dd263e111836d286d262e4c58ba50a8e2e8a4c5c5490aaa337a4c4ce1d061235824c3c9851a92348c17f8d2e930b429c6da82fd1ac9260e0288053066d260662886cf189d25fe009869a92fb175c2ed8d6492f31a9c3548ddf12ef45cc6ce497592ea38442468df892eb16442ca90f892e715f4375914c8817087c20549718a5658ca2b0c561239925be38494e88de300fc95546e18de21b842e8496d87c21fac35e496b858224ba4b4c1dd0121259e087964a92cb0c1c0bc935692c7178c24787792742106a4b0c49728a5257e5c3854f191500a6420956c804f4c2495a91d8803301e401489c5054200644cf83c3058500660138019037e02ea4aed50906b1256e2218e7a92b30c2476945c58ec6523a014c079049e092412685c512b203344a6827f139e00a41dd83b913d227f44cf81a10a9e255e10c91a68d331f5434c42138fda482a035c211042601aa4aac06727d1254e2a795a092a31f54900494f8dd61f6c3c0494d9f46252e79482f707e63ea24a4c66b0cc2393a4a3c263226e1814098494581ca00ba4a1d1d721363902498c1a1043a14a2000c001001604b2496c1070979248e2e385bf0c6d247604e954c921706aca1a91e291e31f2432e92ca918f0874b1d46238eaa151c47788df24dd127e3dc87ab0e9d102e067815500ea102c24f46218c46169c310413d8c0e04f2452c8a51b8d149658a88c70a491b761b5958d1251001e00386dc8dbf001c36f48d7800e5772469c0072bf11d9e00387668e27001c38941b9800e06e20b2c00702c9232e003928a918b001ca9148b9800e5702099c007026522d6003924a8ebf001c3af48b3800e5722458c0071c85229e00395909147001ca95455f800e157a448c0072655020e0038082810b001c04242e1800e0b82435c00724c521a600392d890cf001c87a485d800e456a41bc007221120ae0039078904f001c83a4825800e41da017c007005d174600385d09043093c124824b10423c8417e8f829043093c124824b06123c5240cc24f0492092c7608eaa8feb11b42e747f388aa18d23d2c1050d52219a3d1d0850b311e6e2a78e228f3308847d0479787e60e323c2d4eb0729082e104820a8d57087435546f78fce1bda3c1c0392bbd1e063b1958e8ef7176c9c746718fa619c23b6c7d92afd12ae30584aa8eb30394b1341eb822e07aa04cc5e701311cf61bf96308e4b176c680471f84525802261c56509851c0e04f8f2e88f719fc23d46ed800e0a8403c916c8d830f74a3946ab8f96235a348c36128f11a262a295008ce30dbc9e8466f86de520232cc7d30f3118c62ef86648b9f037442845c580f20a84161451f901e144e3e585a081133afc17c8f3680f302244df85130b8a256415f80db2b52274c4fa86670f6608a428f8e4f0cc2197c4ef80fd016e27f403c83ca8a3f00a428f89e92b3e267a2e2c2bb12b1144e2e28089137e144c4e982bd0b9e0f1c0758027003202ea2e7c9f513c627f432f92908b9703ac16645c5937e02242e580cf0b89172e28989e2811302244f745c58fb248e22ded04f1eca0a647d945ab8f9a49f22ccc7dd0d41160e7998f3d05f23ae228fc24f049a501a044c9bf0a3e022406d95a90f5648222b3c24f04960934102820724e1022604489bf0fda147c2b382cc811326fc28f85030ace16fc2e380890a0a18c2044c513240e08dc044952d1cf627622b3c24b049a19f43f482b903fe481a291c20d0571147e4df8eb301b656a43d591bb1691144e07386872b51143e3e4865f0ef914067a08fad0532400225ac147065d00a60dd8028894311b495c446b8d020ae2233c7850f2e1e0a206c217262e155443f88e724dd102e20f88b1118a12843d094588113006401080888813001c059928a87171f44a1f42dd8d0e557212ac4e9163507ce15482c483971cc439e87c282fb16ac3fa415999aa2e742a78ccc817b2c6c9b1922e80df00ec037408d8076041c037d297083100b600387690eda5722014c24f049a1dbc1da402382d61c64a52400f85820e52003c06f000e088c0be94cd11ca24242c181cb02b21a2c00784b51391001e23380068037178c20c400f805a25f4235817d005202340e5801b0446533447188e111d6208c41687d5001e07d40f781f702a6055405e8a0f250a328c0f9825528ae02dc16e400f80524624003800f0a12148a007c06d02fa088ca6688e512121a2c204840b2ad2008c00786990c22116c4ee401b88d6001c284801b14d502360be8029000e10343eb944f0442493cb5893d31c9e542c08f865f0cc22a8c86586eb09b5008e280838a803705bc223802300360234280c029000e)))) (q (q (ReplayFast.packedGroup 6 0x588426349a99312084403585430f82136c8b987b50406066c4ba89a91a62352469786a905f6258c6a249bd86ce4df24d4d17300d6269c6e78d990d520c044b18dcc934f45cc4d3830705f236d24d3d17308d2121c2c785930b22269c0808105098e34346da86a3089605e42f190af230a22640df890126ca2c4a4d3c469090e269c4d4910513463484710844b02f255ba4d4c469090e2054449812d215e05e469049a788d2121c6868db502f226aa4d1c6a9283a178c85789ab11320d9c9a24989842201ac3dd85430f82136c8b983551b7234d46f38d9d060e041435489a3134e344c0bc812d1036245c4c449a78d5204140358db9060e46a46b6833322fa441448889899276378a3e0c7c11312268e69a803921b2354a4c4c03b007a4364691497592ea00ec01b8d0692eb34d40198d128f83376c2348487225225d44d287c0930f342c0808d7d06360bba3e0c7410996163c2c98d611a46041c4c3851702de04b439d88990f81261e0358d5108d2121c2238459082a342444e817919fd25d689489479abe01ac2348543128e0c0c6e68299130e361a4a3c4690a86351414c89871a551fde6b093991a451f062348487216e179c6af47bd80d637123dac83d0f6a3554894883d0f6a35546e8806b1b7611a424385431bea178c3de84db1a6e45cc85783071b3e224c44c81050d52441448089ab283a0d9c36b47bd8bd620f42668def0d4e1ef43e089631be51f0641e8037282634523dec2f524f11ed641e8dd100d636ec23484870bce00f485b889d109234044dd8d37060a135c6fa46d185ee3e022d8c5e7060626ea193c3c705990c56302863484d71b446b141118a1633f2035c11100d6142c2848cfc80d70c5413581110a1211a42c9859500d645bc2a1859109b612c48b9845b0c0a126419390d901424f64878827907261724b068331098e0afc00b8101017606fc2d889751a4516c62348447090e26246f38d531b3a273ca0e9093137d0c9e2c985910b2a007400f939f09090c5626b89bc84d7021c035411180d6044402e819927e5044603581111c16098c19b8315022201ac13583268a37435c2dc810c864f11a42a187bd0f6a1eb43ca87f7016e1a849dd4315889a1124689411180d609ac23485430b2616442ca874d02225884ae389a909b509ae13187c10f6a1eb44a39603026101ae2c7859300d609ac18a874527710c5618a83271a12352c135806b08d2121c2c7859309ae132c3a285171a46354c6b0816f0076041c28d89a71c15146e6a984011a963424028824308d2121c2a185910b2a146c6aa844b082a224c3f795c701264fda18ac06b062a382c3a1826b08d2382c2a195c71345146e2c985952be90e4668a8ddb0896346a18ac31500d616c41358469090e163c2c987450a2e05bc0cc8ddb263a346a18ac9c90bb601ac13583270b1e164c2c8859509961d1428b816f03324d3c4e68ddf0722344c08383150d7611349a48dd1087a10fc66e85b7003e375437e94e10a3631146059667189127362ed85b101a211a424385930b2a1124a6189bb089e224c17a8d151a1a41fc21f86bb0096007c52b49c9a7ba01aa4c3d35f093109ae035874504d517d62a38b748723354c9a78d9c84d711a42a1849900d6272413585f508b509ae05089c91af2382c193806b27ba142c9af832501a211a424385930b221654b24804b07e60e44198826b130e213c44d89ae939301ac4e0c50b13731d0c67e4989807604bc88f8414930f354c6f182991b151fde2c7859102b244e42a48547174104460c88110872716442c989872202262469f41118b1e164c3a6851680d726e41c9806b107a37d2035c393137201ac41e8dd080d70e4c4dc806b0ef220f46f9406b88d2121c4e485e52986226448087f71372150c4df811109b601ac41ec5930b2a1154afa4111a2e634bc4e6883d022126fe2f282ff224d0e4e4e487f7137211a42438543083a100c4e889d50bca01ac69a8d2709b6530c2fe84b122e626fc3548d2e80d71d3423485430422163c2c987bb0322145c22c806b0932011405093d90b9a00bc09d8392937f17941208893113223b448086d905fe27043208643137e4d7c6c249d59392388423485430932117414c8d9693a31fdc3d687b50a861e544e893c31a9127464e487f7139e179c2348487007a42dc44984030482150c3bc8d7f1a8a17f42668e190d4e248424c49cf9bce1de46f149c98fee0c9c4de8d22907b17249ec47f793720c9c23484870fee35946a58d630bba090c4e489b5139e355c4e88d55080617f441e889b215e354a4e8c45519b9273e22e89cc936b1a9c35489b51ac1273623485430931272632086431aae4d7c6a647f78fee17842f28e208fef00e408f83270fed26fe2c985911b4244046fd49b9864e382c4be89b9137e047c01c87f69383164c2c88db1220238623fbc469090e150c26d9173130e26ec12b8de71bc6367442287790d521fda4dfcd3d137b150c3da87ad0f2a4f0a4ddd4c324ae351a4dcc3271abd26de31e93a4936b45cc6a749b38a12142c1ca49b18c362dea4d7c5d9007642da4d6cd0d278e36724d5d0af00764e02193c25b064e011ca08854308d2136c2c985910b2a097c2dc85bb1353131c01293f6934f113c98e49a59a8e179c92b94c293474f6424c499d9c1604c44cdd387278d2646067866b2249) (ReplayFast.packedGroup 6 0x36e4a6192c3112622746dd907f00ae371c140801086271a8c03587bb04220104096813104c60d5c705826b0bb609040688469090e34f426890671b7237246cc840129860c4c3598893124236f2351c12d27ba01ac3dd8211008204b4098826306ae382c13585db1a020c0c9a488470202206c35c8d7d0d76261a096c0411c1609ac2ed8469090e150c09686a3023e0c0c9a784db137625da351c12d04d6024c69e86a305ea0c1417b8d211b6a063c4b346a38082382c135812d0f7601ac3d6874f0bb611a4243858f0b2226ec6f3872317b2051c0a58b1916ae15245ae412d8082382c13585db012601ac23484871b72343c6e7803d29862274424812d1a7a1a8c9b78d988d47063c18ec31912cd04b623484870082382c13585db00d636e4a61889d103a00f42a1811f025a136c8b98d9884d7024c1358d13063a44a46af431d8082357c9ea941104d6382c035854304221eec6dc84db1bce45cc18383551b3a1aa4af38911220a507419986d684d7024c0208e0b08d2121c2ec826b00764f5468493dd063a43146aa8449082645e4426431d80824f5470585d908d2121c223831d082509ae0208e0b0bb2024c2348487216e2264480826b100a34248628d550892213409884d70d4521360358d510082382c3d6858f0f7616443a78d650e4626d46678cd30a8e418a402c0411c1617642348487216e227440e809300d6150c10887bb28224f544028d790262136c09691731a1a0d548b2480580824f54a088e0b0bb211a424390b7113a207403585430f5a163c2c987bb22521d3c26d851722e644fc862812d1b32367c22487c0825b01ac082812d05f20c046e7426b8082382c2ec8469090e42dc049826b28224f5419b9129088e010470585d9012601ac2a184db22e61ef496187c11b9e36643fbc30122ed1f0644a88f7112641fc068861f0e4636d46fa833313191ef60208e0b00d6343c6908d0d0e4658d219bc04127aa5044035854302620cdc26d850b0f6a269c68747b5842201ac3dd80412822150c09884db22e60d5436bd1651af109ae22380411c1617642348487216e0c7408f826b0d4701ac6a880931a12010470585d908d2121c85b889511ee227440e889320fe034430f8723258635946aa84cb131a0d843fb431d80d63544223889511ee010470585d901a234f430f872309ae3592135c06b1aa2226448080411c1604c46b28723136a09aa049c09327aa0c746a980370dad0c7602087b50d46111c0498d3d006a1b5c18e805126464f3a18ec31d0262014c9918de68daf010470587b50d46111c0688469090e267449c8d8d263a227439186d68f6b11a435184470082382c03584870f6a36e2351c0411c1601ac23484870d4636e422787b5927200dc98e889d10e235aa351c041012634f42c781770b26145c0a393d509ae382c0688469090e1a8c3da8723060a36346a947b58082024c69e84d71c1611a42438de7089e24e401b931d113a1b5e4388df08d4701047058bd90e46379c6b282d9889e4dd20bbc04100d61eb43dd84d70e9d024e020806b0f5a1eec08f817705b21a8c04984cb0e9d1a8e08f817705b245cc0208e0b00d6111c3518db91b321764082914b06020bf46e791291aa11a8e2348447023e05dc16c9173006601b40208e0b090e1a8c40288090e7622744d6810505f204b2351c03300fa14744cb4093823e024a16cc06b008211a424395331b9226746ef417784060844036806b023e066c0208e0b01a211a424387bb096254cc16c80930e3a566c3798d8d167a36e4181817685b3010408f806b096254cc0988469090e111c16c931d1b710b660208e0b023e12c4a99810708d2121c9b4899d02ef44a46a9409384060844036806b0336163c2c98516808301ac2c785930126135c26682d91b72377c6f386a70f6a11640c780410a2e1c7435191911aa6179418286d7122244140bb87bc8d47163c04987b5031e164c22c85170e3a135c16c8de7099a377c353806b05ea1a8c6a985e50dae244488283190f7b36e410887bb06aa36748d493c12ba51ed604984d705b2379c2668ddf0d4e01ac6dc858f0b22344c3da87bd05ea052c3518d53006a17943e082570ee62114589890106321b5c6ce836710991ef604984d705b2379c0358db90f7a0c144af47bd85b2344c04984d71bce13346ef87bd0f82257e8c98d528f8300d49a047bd85b2024c26b89ce8f6b0b64689809309ae379c2668ddf00d636e42c785910282051c3da8d53006a0c149a0895f0aaa151c5c247b58126051c8c946a38092024a16cc2d9012601246af42d98f7a024c26b8469090e179c4dd83051c2d024e3da806b0a861f0426d9173131226a44e482d90126371216cc2f523222612049c9c90076084403587bb22e60d548d4845908d2121c0498db51b020ccc16c90b70bce504c6b242d9820a164c2c88893113a441440e82d9025a1a8c0b7917b098d024e108806b0f7645cc1aa91a908b2100c23484870b2616442f190af113224044d18d6900ae024c08084c70b861a8c2dd86d70e3a18da049c469090e268c6b48243215e227440e889300761fbc0978093037e50624d1d0af1126441408289a29393084403587bb22e60d548d4845908d2121c6988d491a5e349c2f182fb06662724a6194131a45272635485930b22224c44c9105120245f436b81010e3a)) (q (ReplayFast.packedGroup 6 0x7fc92844d187ca057c0974143845a134209ac13502861bb24b6c37b027d259e27d802292bf12fcaa349558bce530a4a3c6ed057124de154829292430194030812e8cff081c87b90650cfe12b247dd31102c6131a47cc5e3230d23a6180941c91ab235488f801a90e30744097485f81ce4462426c0a7025d20f638894e6906f1d5cafd481fa922330c3318cd688ff120423f864b0a7920168348bc717b20d945e44011802225b23fec01112a91fde00892aa8de30044378413d802204f20e5c01103951f0e0088f008f830044a8247bd802259aa3ddc0112139065e00881968f6b0044aa847ad8022587a3a4c01129791cbe00893b48267004409946d78022556a35ec0110d791ad600886b48d730044ada427b802209ea351c01123691a1600895ca8b2b00449f345938022500a2c8c0112241163e0088e128b0b004493d452180224262268c01125c904560088114899f00448e740598022016224dc011126d10a60089136872700443a44391802220da140c0110e5d085600890d282170044085418f80221f0a097c011042904b600886bd288501ae01f93de80ab00444aa844080832eb44c540119c2201ac02094131abe004470382991b22027c10840419bb601049df8e0a8083376c020806b08b2382c2ec92c31bda340c036812d0022381c2c284d51a7a00ec29084d30992106470b8e031126227444c86a7020e1fc445e881d120212eca00812f2bce2d0c26f81a1042e05fc40f88d10ffa484c02a849b11d1010603580111c0e163c2c980410a2e063c26984c902de0e4a020c0410e3a004470384d5099234f46ed812d1c2e55d43538e0284230794a0c42038b8616ec31a40d18bfa23b2035c20301a201ac09693751a25080e0088e0709a6004470384d501a2111c214835b04221eb42c7859304061eec0cd85170e9e20f41c840d180d610a41ad812d0022381c10887ad0b1e164c10187bb006a0104140844709aa13240cd85170e3a1d3c41e80d10bca4d0c4bc86a7089637ba140c041085201ac09680111c0e13549ba8d351bce05e4214806b13064c8a035c2811a1210a4268806b02f21c740968d53099e382c41e87411aaa359422589b52ae901ae140806a89a30a040088e0709a2135469144d185023424214835b025a004470382110b1e164c101811f02f2066c02085171aca13242238d530d0a3582214cd1b09a23714140812d0852382c6ed82d91abd133e09680111c0e354c2ec844f2306358426791731aca0cdc6a744299abe376c41e8429089637b2290c12d0022381c8c18e03099e45cc70b83371b4d10a609685e7006a090441e84050022381c2c785951bda38443208a3f1126227444c88bd103a240426a84d3099234f470b8e030d4e041c5a190ad097a14841f988ed296e1b94b0d8429195513466fc80111c0e16442ca93a885b71acc16d44698b7618ca20fc03524ed101e01a9320866f178c3fb428184d6371402087bb04d61eb4203874f107a142438e83370022381c26a897509920a0409685930b2a2cb45958b2701a2107c69b8def1ba2178c9ab44078082004470384c909aa0cdc2c782810b26145c2238393825a34f470b8e030d0a376a19bc0111c0e135468d81791a790c4e18b825c850309ac0088e0709aa44fa135c32104b504b609680111c0e135469e80411c2e0c246af417785ea4662035c06b1a4504c60128294825b0bd412d40d19a42379c2258df48127004c878406b8022135470340418022134c70340118126135c049817700825044008816f1c1611a4243858f0b2625f42668517088e04c403580d11aa635846b286a72bf903460358131002205bc2c7809302ee164c28b8447099a0104a088e0b12fa034423484871376379c6ef87230d4e04b430f406b8262024c02094111c1625f40358469090e35444dd8db88263024ca08801102de01ac17a81311aa2373c17f89671b3104c6008816f0b1e024c0bb85930a2e111c02094111c1625f40688469090e0db430f88fb1136104c6a983051bcd04b602080932822382c4be8469090e23ec47c889b1202104c68b8de6812704b40498d3d0262379c183826a826300440b7858f00821eec03587ad025a1d3c2c98517088e04c4a9991731a7a024c0bc8e0b08d2121c2ec89af00760cdc3de92c30f8109ae008816f0b1e01043dd806b0f5a04b43a785930a2e111ca99813122e634f404981791c16379c6898d9d0bae1c8c3da86a910bd04c6096953322e612c402087bb00d61eb43a780931c1611a42438393065e25f45ec87231aca26ec6f3412d802234f40498179025a0d7c1b3912902624b0c6ed80411c1611a424385d9135e26ec44a93471aa904c60208e0b08d2121c6898d090bb226ea096c0930082382c09880111a7a05e4894812d1aa6344c2ed8d012586210452c8dd0825b44a44a380930082382c09880111a7a05e423484870bb226bc4dd88931a1241fc961898d1aa9024e0498469090e010469e8e0b00d636e42ec82110f7604c41318357225235444dd82f505fa366435d82ed0746373414c8d86812711a424380411a7a382c0358db9135e226448095331b9e45cc6cc83010d5224ec6e6401180d61a8c13580411c1604b40988313269e36642ed85910b2644046e4810726921eec108826306ae1aec17a82ed0746361c20380390126343c1208469090e) (q (ReplayFast.packedGroup 6 0x3ac66b947d006e1e0c6ad8f291ed6275432181d5100605bc0c88eb90a5a225c47e8843090e19943b983d507a20c3c1cc8dff1e65210e301947d13aa075407f86d70d3e1a74641954b2c7a110c24184eb0a6e063a296c41b2972121c2478f5f0a5a3d92401d47d072a295c38c8cda8f070a647dc8f7b00a2337c0b7819100ee3b3440188430f05337e1ca839706620c3c1918fa32b3a3b3258cd0d9199e03f4160869f23ce180c15f91d70c6e174c2f48b1919bb3ebc7a5829920352c668f380eb16323da47fd90571c1a3a6c7ce803d28fa0c144ea80511a8e0754423938d19b92c6607f80eb28fa335c01b8b191ab63cf478d89d500a2075466e816f033601dc48e8809090e588a66ec92f24da336e28b84432412552a58cc03705323ea47dc8f7b060a01446a38847100e375c03b8ecd02de0c7458c4cd79cb20a647224cd59e723fea667d5c7057e4f82666c64b0ee1330e326829093d70934312862f13d610f4387802c99570f942e88a270b0a5492652c6a91ed53256326818e9917061ca3a4c839b5a51ac02a4c7b8e6a1f8c1269359005a1eec32693a498e3300c8f98c1c98bf2f445e38bb32bfe2f3a5f1cc5123e6304a5d6cbe3184a2eecaff8c2693cb1ff44f2812e974b10f421f8ba38b6e4e125cecb1f164a0dac59a4b9b97b22f245ea945b163d2e4e5ed8b3706da315a5c1cc2b23e630125b0cbf118260d9462b4b5d93d60ea402a4b5784d60c5ca924b45862e0c841aa42e985d251ea59ec6010e352cee137802e96330d4449749d197262e445cc854713a127ae148828f0b8254fa0b6c70f02d926d64f589b515870c147844ab1843e2b0a554c6d702e12a9e2a3912a954b289c1aa4aa388b225d2550c3d12a9e0f52008c3e100221ad426d4a9f82e2060c36b49858fd60f84b018a850f12261254ec0a728b92a6e56b807518412a661d182ed0b924e9254bc12517b128de35a8a36952b19442e84a938402083c0cd4a7d87aa29f41e84a47814e0a52344c22d03aa02cc2ca8a02808320cc5238041180a2dac605868918190106b3180410cc6595c5bb4a9197f61d5c6284a8f8c4a00b41c883d0810702b40f080b304ce22c44138082951b1f3c3954a8b8fa21f1c67b4a89816a02bc4584a878bc6179c7d38f72950b17a435a86fc923b011448e412b82f204aa541c1791e0d2a0616f83d094ef13544e64a4187c6063c10a8a408ed31944389413b827600ba1dac7690769285e3d88a768f6b285c3da4a7f9fc61c8c80e452f875a14bcb344a7d861e0ed253dc4ef025d29e62aa958082cb02b40b24a6b8c9a29aa53bc651144d046e08d84da94eb1dbca464a738122027c1dc828e94e300fca3486f094df1b5c06142e3815e02dc01783d103660b8a50dc01d143529b68588b1a94d70eac1484a69876a0f42238c47110a120f63f3883c94cf1ff42214a65924209ca531c4f708891e463c5879094c3176c0934a5f80c209e252ec3d1210a0f2a52ccf451e5a0c047584a5786ae0d64187839694ab300c611966518391cfe12d942921ae0ef439f4a219e8628847714a538e220df424e4a4f8fb61a12504d08304c2004c5044a4dacc22ff2440cb6f11022fda525c37b247d29261b18bf0948f2df46098b3718ae3144aa18c30948b10a413c4a43843a086456942e385c60ed2520c7690ba128f62aa8b8294774f8c03e4a3984462ac251bc6bd09b501060209196943f0a542e08a1e946b415c391905294673c3c778844f1c651e463c8818e946307940484a2f8cc62d82516c3a903aa0f42515c13d088128a65148eef1c62112c77c4a299452113c2248e2a945338a42268ee4944f1c5c38a85d0944b17241794a238c96063a3f2c7e50b49288617e8fc0943f172438d473f8b724e92399c7330e7e063a50ece3f1b5e113c77d4a1b804a05b2277c4ef0a2d28661d483ca942f0ea40974a1589de05b23a5c207041a1bb478c90fa8e731ce43a5818e826b07fc1068135033513c603384f0942700dc2ec94c09423060c0c6812e941f13b422d4a0d813a02ea505c7110e9d28262db8278940f1834b5b44818142120406185c121ee09ea502c09d1eb509ee1318d75025e20ac13d4a0384f2232c415812e940313e458d49ff8f621e9c3a749fb83be075c09749f789de18341a7816d0a2a1c6a4f9c4f7257d169e01b80510b4d27ae4da8eb89217027c327912d121612122d3c07b287620042d38c948ef70c249ba46218ef649d431049e98bee064a45cc8b907211ef641387bc93cf176c957939a93cb13b421f41938bb2507a0c2c193030a1b5a4f1c0510bf24e720c3c187032a04ba4f0c6d7017d2776465812e93ab03fc07c812e8a4f238c46f88c911a21384271879d0a4d27463aa926f11c6237c46488d109c6149e0f78526823b081c106811c939f1d9c4cb48b78ce622da4e6c3d5294e0cba4e4c0a9025d26ee3b38538936b0c0c1838f6a8e871d0c31b8397072a18047a349af8fd2145a4d6c5e50072442a4d4d0dd0909269e2c282ee933b1a74a9849978c961212105c5350415262e9c186a2931314dc242453f8ece14fa016c3e3005a063a4c3c0af005d26161f087eb0b25260e4c1830305ee3b624c1cedf05fa3ef24bec50d0c7125e62aa8547173525de0db81b3005d0a9664182a518bd13c627892a481ef1654aa540838456020c07b812e92eb) (ReplayFast.packedGroup 6 0x1a2601589f90d420afca8b86890d1600ac07e89f90d420afca8b8191147e335c0758a8f12c928fe01582bf13f21a84a8b8a3e96af00f4b204b199632414a509d37b09463c3c17a93d68fe3116c80687f104b6435c2db905316ae3dd45098fe88fe31ba43f88f6f14263d4a3f8c0530fe240042518c2106d6300a58ccf69151f176c3f840238046145a534c03713c528fe7da82991ecd27e601582c10fd203f44bb49eb840a29f405680b30e1d272e497818315122d843318f2492ef39ec4bb42e3a1ae16dc023825b16ae518c13a82e293130c5c534497788b631c24b2cf6714263d2a491c9d313f254641b289ca90cb07541d283d09087057c4538e388fe300d4a60470f9056209c1ca419183221a267d882991ead064634482990322335a344ccd7089a3ed22f3c31b1af512061b78c0685af25dc1e8409384c2420c2db8092837302a40dc8484832311347b340f7814e322a02ad5af072d00ae34e80f701fe0b0416b80550c4a18bc86c81910142356ca3e87bb13aa192c0158988832303dc31782d72c7a064216bc05521b23da434e805521b203dc31784811ab60284a0786290c4a03f416b868889031a74240805521b203ac2f390d91e963d5c7af848b00a6557a2f3c0fd1c89120607b80fd21b20b5a202c03312c90b5e63d91e68323189472b405581ee0b5c0c88e0d05821a7407f8055005658f202ac69d1c1a18a4312862f0fc610f4a9680550e1e1fc216bd40f032203dc31486250c5e1f8c07590331c1a03f4160869d1d36014c63d884313b20b5c05089cf20361a141c985e717c23fec601835d09450b5e0c880f70c5e0afc07e869d18f6210c4ec80ff058203e431287e31c1a03ac20285fb2442248438886850026007403282d6880b1204202484381fa43648f3419181ee0afc432829303220a644218d8f05821a7407f802a8a6f123c86d402b814218a4312862f0fc61cd43dd947d27660eb40ea8537151e00ac0de4865832203dc312862f2c7a395a421c0f70c5e189421e870f1b5a54b415f86290fc60b0434e80ff13d6363c3fe87f183aa2a3a344c9d9139e1eea0c8c69d01fa03dc86c80eb0e821d3463d91e705323ee47d48fb119ae014c34440f78322115407b42838bce521a07bc0f721b20a0c7b4443184fe2fda141c0ff057e10c4243828304c648846ba801328c6248223ec9ad1e0d0a0e0758191088e03dc07e82bf08621204149862b0c4e121ca07847d0fe23e5401a8241203640cc7ce8e0d1f6e179c03d8591050620023f8c0f701fa3a6a240c4811f2a406c2f3938a890343ac741443181fe1a7c34e82bf01f203f4a0780f7032218ac313844701d610c412582630bf648846ba83310026012c00e88430902273c2c8834506961c645138473025a248c01a87f11fd23f3481082f710ca574a491ce831cee39a451f8ea0908703fc21882631aea0afc910892100ca007400985fb04961a7416080f9032218ac3138843142e0b5c2c8484387524d423f8c5e7287510c60758191088e03dc07e8404850741fc3f8840300ae17f46e3843105064ac2202d01b20663e7474d85e700ae50ea07bc40501ee0afc8eb40f7880a0afc910806100ca004c07b940f04c635d412590d901fe2754421848709022814a1e4843880a210c15f9221032203dc915804b21b2111c0758f4b2abe335a07bc40504c635d44918487057e4884009806528c603da491c4051086248c0c84a3fa5c60bdc8a795d292470afc910804b2456178414c844721b203ac7d7943b19ad210e20281910c4e36cc00982bf01fe03e49a8809f04f7092c1d4827a85c7036417144ab816a00ba202c191088e4364075840501fa335c2558f4b0bbe3c6c0288f4b088e03ac9c544ab853217844218fae880b0afc0c8844721b203ac14980fd080a3d2c78d8e451ebe0144245955e880b064415f935105264f84b1e80fd0c9a17249ac844701d61014876803501fe16444918a3f075212aa51fcf9300f6200440487f120fe22742189009147e40b2218c5fd0862263426e83311679248e7c6848b1f2d101622a8404895727543fe84aa880b178412082bf27c218f41499351088e03ac49180351f262c64ad1955f00f640448048801080a0e8c2fe907f11da3f1c169c2d313192c66075955f1f19248e1208e7d1ca63a2420092e3074617f44498e6311da1aa43598e9d09963a52401c3d507a20c3c53a47838bbe1de48d84689860a432216bc2631aea1a2440194628323333c15f81911246436434580fd01f20b0407f87831ab639147948f691e96190c2ef8b190c0a45742fd92210bd20cc4009801d02ce24847b5868914de121c48c8893112e441447e86650ee60f441ea8399074a0bd479986a905ad2c662ef80fd21b2391407594451e351e0e07e82bf03221e0c80d8e9b1632012c02892211f392c6607585e727163a6a3c1cccf21b203f415f819101d6335c14c85e11f5e1e0c8eb8843a88a3dea3c1c2991f5e178486c80fd19ae0afc075940f1f62014c3c14803875a12643c883d08f07305c5dc943b0916535a296cf3d05323ea20c8cccf21b2337458c90d9199e03f48f386030c6e17a415f91d70d3e0b04ae380eb0a5a3da482b8e0d1d363e7401e947d13aa01440ea88431006121c0b7819100ee3c1c404889d215d14b630186370bd2174c15f91d70d3e0b04ae390d90d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ede3e392648983145c26087b6916b546445a4a139ff63f8c2478ff6933326646154a0f89163fca4fec117025d22064408c3086cb2fcc5ee836517fd27e65248b3685a331cc6628c99198e0b4464b49ef843655eca25870517cd24a63e6933d125127ae2e4864d167a063a4f2c85d1529274e2a889d293bf15442a98b9893a71f2c8cf950293971f2c96349af9d2e405c227904c935323141c94989892e136a4bcc22129c90c360cf830c92ef01149ca427384ea2e8c139496b924243c24b2c62b0ba1248e4d485d090cb02b4059802e82870f540a183cc90971d8c0c74843ac7e1a823b4c7b10ed11b7e35086770cf21b7a3fcc4d1295645623dfc49f0d411e963af8c9a85af232c16b46e18fc61a8433b86790dc2127a3d1d5610f4510a66ba84288f4748c442e471b8b82172438d82148d7307544ea45d3827a299a29ac6a121ca4fb227ec18f0d7a25c4666415982b225e45d0854919a112ae2a2855316e90d8e05680b306c51026aec8444876714d426d42458aa209121d6c3b3022e0bca1b1c3e5105600bc097811706b10b8e5988c0d06c62faa160c3d507a20b7c52542bf89f610fa142cc450a9a2dda122c55716ed071e9048516831305540e34173acc63012081c3e3025d00ae829844f2035000601580010fc61a8433c90e505c6142472b40838dd656e2007cb09166e2c94b0d8b2e800303fc07e82e3001e000412d90d70b6e011c124826b0652066c4588173014258f2020c035263d000601580f90a5a003c020800100ef07540cb400181d600ac16082e301fa03e40078189057e03fc2968245050a0104000835b09f601dc0ce850b095501de29687fd14fa58fcab84001a7861ba40b7852d1ed228cc0cb81d510ca0f5417a803904ae211c403881b2692000408280771cd1010601582bf05c603e407f852d001e09148eb80fd03121fc4160868b01d648bc04180410a163dd2041c00f00561fc415f82e323ae48bc14286e9031214b416084471ed23fec4918b6101060f4408189d5033a0eb417480731d6e1fa427e90e50d710ba65bd8b6706ca2daa081c02b01fa0b0400787f1057e0b8c8eb922f1ff641a4491844702de05849f8818321ca2a2451987c50fd23c94680884710364d2400281030aae386c8e98c0c850b00ac15f82e301f203fc296800f048a475c0c487f105821f7487286a10cf242140b989d503aa0ba491788051ff50626007850b005614b40c489d503aa0a142e9835b033a1024255c2c1095629542a1932c8ba700ac296818913aa0754160828507aa003c07e8f78850b00ac296818913aa07542048285001e03f43f882bf05c6475c160868b01d61f7417486a1245e1e8c8428804831310242e98285001e00ac07e87f1057e0b8c8eb82c10d16019cb1f86a10fba057c0c480eb0f46248c4e547a38dd20a5c2bc8f3914d23d32204c285005603f420445d389f6003a296c7af0f7e1a82174c02b01fe03e415f82e323ae0b042cc87a314ba0ba41c74409a98e0c4614c94ec850b003c07f80f9057e0b8c9ac8245813e4f8495385c10f6a05ce03381610889003e01582c1001e0e5c1ca835b12ca1fc415f82e323ae56bc52b820500ce58fc35087a70fba1fa44f58a7d13a627bc4fe80b7232e15444ef40218bf2212c696400f801e111c01580fd0fe20afc17191d70d1603ac010824921ae011c2db85d3048a25ac0b94245a4da0d5c45a8067014258f42224173850a39c2010c00f088e259401580fd0fe20afc17191d705821a2c0758021008224bc936835706a6019cb1f86a10fba0914188831d088e1ba40b9805113c6584c01a8f5282e73c7c0b98ec68623111c7b78f9f00a21ba45094245888e393418e8e83172a38ca020c2971e8615e480080350bb6278a010c02b057e0b8c8eb87f105820084491892f24da0d5c42180670cc658fc35087dd1826315c1b78b3680432594296400f80561fc415f82e323ae0104009801d0042019c204825b001e22d4122896b1ff5003e188800e848b03ac345802b057e0b8c8eb840921ae174c020802100261fc400e88b512d603f4ad689650096096c9ad8245050b0a147fc44ab9842300c8528b6c850b3f8c5348f84848b0bd472a8e751ca239e473682450c8617e420083170652397471387a50d5200ec08282850ff11026171804100ce00ac3f882bf23ae0b042048a57072910260208021003a004c01587f1057e0b8c8eb88b512d63fec01589650082008415f82e323ae004c3f8801d116a25ac296404180561fc415f82e323ae0b04020839514ae00ac1608041072a0b8c0b5963f135e1a82020c02b01fa1fc415f82e323ae0b0402090e50fd210241ab896b2b5a56aa204c02b008243943f4851709da0b8a020c02b057e0b8c8eb896501fe03e4160952d27d610fc350926d0f8a1ebc3ee87e912d613b44f286d7081221941e88a75036612ac020496581fe03e415f82e326b2259403387b492cb00ac15f935901fa027c4b293e10b8203e495382e3088a283c07f87b492cb0afc9f093590b8203e404f92a701fe2d7417147f18f523652344c5c108890b8e1719033005603f417189f90d420afc160868b01d61a2486b85ed1d3609ac3dc849f0fe11a2601580fd05c6403434580eb16323a6a171c02b057e0b044fc86a101fa1a2412d90850492545c3d987b912ee46ec4c4820505c5) (ReplayFast.packedGroup 6 0x418694510f290c361dd83c7078a1dcc22380010032134c26b86f50dc6284c31e80010d164d44060933f052e33543288037082a11742378897171a23f469582a50c622882152cbd9179e2ecc5ea8ac70fa222da040c2bd058a115431586270d3e1a740008019054a174404081e503c20042040c2c50d6a161415e80812232081c8ba83b507a6365c1974081888e00049f080c1010250d405081710021020666a8f3d09324dd426a8a2105320202152c4f708aa18ac313800100321724152911908f6129c1068d8f08de11dc1a8897728a6440406083c3231a136a152c5c909ee18ac3138611088e000400c830d054a0ee41e1944703ca284c26d908f159a15b424c871b898e4b246c742a5888e000415283d305ea4d44060848719aa0b9e7c08f3c854b13dc2e4800100320edc38d82e714821bfc1528a170182511c4b08473257d0a961db83a30182173c5ed8bd90f8e1cac48d885904fa0a4c24c8543054a1f1c395892511ce230ca0a8b0c861b1724000801909a6463450982f507860edc18d8d6b1e6a030424c8d8f0c8e11cc1a886ff029e30046da85f5189e2efc5488bfb16ee30cc3e383df061936d67f28f811e7d17d62aa85f498032f146008ad9187259d4628461da26218721ebc3d72a351bd637186f50ba136c67f2848d1fc136b652d835c99bf43e458c4bef97de337a613c06911690d761ae933896bb313c606836b17a92b365668c2b185e2d746134b1996323f8a204d06f04e205ac204882a9b57007c58742e595020cbc0e782e50ed22cf21ffc6f3253d0dde1bb83ff04ad369e32687709b43307c6cfc65f18453676214896a9af739046bd4d998fd2488a2e7c5cf1f79365e33d80012bb24aca6cac26f058536461fb8a6b031d2f866108be106c22f2a6c7c5d1167a191a6c6c60314cd0a3614682b89b1703348cd40e5895a0394910413b813e4e9409d81ce9b0f164c2e84d8583c203026bdd26d087a4fc4305835699b31b24adb4cd38d0e3602665c35309e20d425cfcd7b164d2bf66658cd919a62bf496e8b9e9b03039c15c4d7f955a2b5c1b78ac89afb2db45658c1d18464b7460b4d7b97c20d9c6104d79ac424cfc30184431b5a18dc93695d90bd24acc54a4d4b9a96301a38bd26d041a43ec38b83569aeb2cc459a8b09106a2cba51fc2a905860edc1488a3f051d35b615c82c29ad72cc45568b09166e4b745954d69893202844cb4d658daa4aca587c01d037a2482585cb0f236e2c2a54ac32f152a0bcc00b80250226275405d4a27944e0d4a6b1cdb305524f326b0c2c3059a036c15c4d5faa4a17ea5a8c0370076389a5a6cb4d0cbe2d4215ac3f707ea29ac9b3953b056a063c1a787b49ab727f41794d57837a1ff236dc09f01851b5605084988277011409d45a98db616a436a4ba1974245ba6aac5eb22a1354e32f87c912a535462b284a09a9f222c48492149a9b0af48eb4d4bad1a51c2085c0f902153526627836d16612fbe5f78b3506c22c825f7c36d17dd351614582c286bb596c1ae4d43813e350615695529a7f42ec34a4d3d9f523fec69bc2991e79173e7fe82ff1e79157e2af85ce9a6b488400f960e858b0f841624d318cda565a66dccdb184134be30186349a5727f417846eda912508a1f6c55f094d0f9e37682c587ce0b0e16282c281030fb404082fd06123e92693d12d2135348e6c182b8949f1d9452746ed8dda346e07e808e9a274bf46274cc19982465c64f4d039fae0bf47b346f19a26110a376c6ed1a3511ae16f8a410f62289c145954908d51bb607e82c301fa348489d8b950cfa00fc3908d0325aa1bb415c83bd0de244b424c4d2181fa0b3268acd151e9d32966528f329a3714241cb4d1787560f3268ad02505fe3f22684cd0905990b1600082c4867f0cfc1d2812e9a27447409e4d0f8d0e4e22686d1c127111a2684d86889a170004684d2230585341e84d916e9a0700fc5ca80be99ff07740ea812e99ef1ee450b4ce38b6e45fa66fcbd9178e0d9c58f49fd822627f25a7cb4f16510d76590835d164902060408f2a99b72f2c1b68b2699a33b847a082fd1f7d045e5e4944f17a9040eab586bb022e044c08182ec999f2f64ad98bca999b3054616861b185d329e323848297df0d7c5f74a238fb61d3a425c7e11095191e3238a229933157caf64b9d973a325e64b836f2a4d325eb298c1099171a145224c7b98f60a4a5d1cba3181d27e63cf9268881b2c9c60e8b6d184610345fa426d93f2304a02bc0570bfa41fc1364c838e220b82639cb3318e6303a41bcc2317ea307441b8b6c98f74b7c3fd4a8195020cba234c5c308d126c64d88b7898e70dbc6294bf38a92312a5d1c61b182127de03289f6805b1f8c01649a38602268a498c5491261025e2018096826708ac09948d580762352478c54b11e12a2e3e78a8a92bf1dac4af496d8d7636aa173c16305cd20860af896c8ac31f7c2b04819904220621d6c6c3075910a6131842885c354641704ba1a136475a378c1df03ae1bc25ccd40b0c392e5600a910e971b026c0744b5d844e230258cce371ff52796000801913c92a964da9330952b07ac1974645802a1912440c88118552a3e6068bd506d22cc253acca70aaa2e32534d3f90f9632f252ec3552a3220aa52acaa504960d42525c4d522bd29261b78b6a947f170400e90f094673034627836f1661)) (q (ReplayFast.packedGroup 6 0x13d428192990d3a5884ae382c305724e941ea8b590b1e0d4459e413ba1b200440c987e92532000434e85032b8e15c42d2820103fe006409d46e180024a6c060413ba67e0b0c15c870302761b7e2c996028aef15dc060419380221fa411e85a500024a8ca2941918322403208dd0e103250046008811b0fc61efc008811b0fc6000400c86de82471a9c0914431977610c444046c380ea089c8cd946e8ca31f3449a440d8762369a1c8c00100321b8208dc0110e6a1a743f1800100320b140c7840d0586046c52d84230b0a08140fe820d11661934267411b881a004431480010032189434e8735058a0e4401683cd0022103439a86290002006434e8625058a0e44016874107a243640f081e502360cba206c0110c52000400c86250d3a1f8c39a82c5031e0e4401687410c5e0af4661865122e2108c65582cf02c651f4b0783c3062e479c008869d0002006439a802d0c5e1032356c9a31cc51a46113926e8ce73fec7d482991e75194600887e30d3a0b1400080190e6a00b432886290c4a063c3b383910e820f4ca2381e50ce61a94344c4f9146e4afa339c7e30e6a000400c84990c8e28dc459465180220f0c34e87e30e6a0b140c780010e82436427c83f50ca21b0c197817114361b5a328c00101824364162869d00321cd401687410fc622cc54a86470837135424c40818102106a2bcc1e3247515b6a278ad2885f2b24569965515b10a5e452842e81c74d6464a93a4802315b407190d9052e0044000825b058a145c936892f0fd60f0c99f853e8adb038c86c82970022096c1628f5d0a2e0f0c936856c892b56b47fc8fe31f0a39c42ec964f12710ed67f384951cd90a5e14b90d901c7004407183b50a2e49b44978bef07860b142b6c001267e24bc3f58b9f0a7f565473d90e514550ed607180110002571c28b926d17de24bc5cf83c3057a4cfc9f083b50d5a479a1dac3c324da0b14b1095c70d3a000400c8d97076e35e454a85e909961c4caf840e381c60a5e00880012b5a30745658c21052e488c0d28bb8852f1facad540e3876a0b0c00882c52b8e1a74000957d0a7e0ae46c080e30d5a0a5c66a94ad2b5514fe3818a9d055629ec2c843b58022571c15e93e11a790d5e5bd836716cd0c36628944f1825064e0c98db1091e283a16fd0011fd23e245a8964083273fa47ff84891fe90046008830d0f521eac3f582c308b6064c5ce892f24da1c5c1a98a5705720b7c1da41938022000418687ab0fd60b0c22d8357032615b21abd0d704b60ca4023873f062e16dc3a582b88327121c000830d0fd655f4008845b05861f743d587a70f521f141628019032607840f281d5017202c424c87fd116a00bc27b84c52c92039c23782b90a424e9426d83bd0d9214fc1ab857915a6313c61e9585181915e62bc871f20ba49644448be9165e1a446244579959230446058227154d14fe5ec8bc9158e560c5e844c5898a4fea0c9c01100020c343f5957d05860a843ee87a9058a111c345933f07a20f5417a84f7032628b41558091074604bc00b959883271ba40c98cd5134a3d021dad12d02ce1a249d243579886304c62b958315b10c3600884f7061a0b140ea81dd0d42116c3fe963e861b000499f884308b5064e14b94850af105f620b817d0325004686c801085cb086455942a5844e08745554081a16a18c2008c08108aa00040088a330586217c6bf91f3164a352c60840d58cc61d5c4e9401189ee0b1422a862b0c4e1a7c34e80010032035488c84a72bb208344b08171002217446c7846f06a2030435283b907861cba06ac30d07ea0af404082c50d3e1a7406a83f5057a13dc04082c50c56189c34f869d000200643af83c507760f1c2c8944701824cfc2be8b8d229a126400886f508ba11cc6c78d2b06a235d4152814f1e6a0db45bd8ad7178630dc5fc8c6507be19cc45d40d589ee18ac313800100320354542944705ca514c06086a509b600440ea84c70a7e11744da82a485cb0004313862b01aa511c54284f700320b940f281d50162126426d8011124611cc880871a85cb0004a238b93136a0b9206ac4f7088e3324000801907860edc060933f171a0d5c4b080a102e202ec00880170ba211cc09681bd09b61f04364814f1ad6300479a83b5177e2a4406a43b58bea0ed406b875516e910562a78cf086af000400c84990a8613542698565065e0b3c2c289fd05e6279450b875106ae053c6b58c011e6a10545df80d597f62ddc619819f01a9105693788df10f20ed45ba90d516d10ed65fc8072861b1a7422a82bd0526129c0408001052629ac9a883bb076e0ee41d485411ad62e4c1728d4906da1f2c5bd92ff18910b965e78b6517aa4b745634081a1b2115404082c310be0a8431586270d3e18442238001003213dc172875f061a1e043ca857d19be2662186c7730002006434584d30dea284c31e8acd2c9a0a5c66a8037082a224c44b907f11fa18c47f78dc71f110b9616182c50d3e1a7400083b5061a0ae4103820d01be0b942b6c99928a6284a172c00102e200641728499146e136c6c7892306a211cc88042e5800200642bf94a3092e0f441728a40861b0c3423dc9990ff62c62186c00108f61264186914888f715fc53b43b589a62a1450982f505cf0b9c7f1430d8b0a027c0b88a37065e528a040c3f5057a0b14313869f0d3a000400c80810ebe) (ReplayFast.packedGroup 6 0x286c313862b01824cfc1f989b3061e1e941e8846b0f721ecc33e95170c125472235c2c314820d142354a1ba446285e1f982c29423513c2a889ea83bf03040ef89e0941f17642094a0393d632e24faccf919de53445af49eb997a32bc8838b4a93cf089c51c49a79e063f5480b88d520a10f8e1f189a693cb3f1c7a59019269e3ba24efc3e50686475c87d8cfe93a7260c75c82f91e6526fe7248ea305fe39924c4cf03209a3d949a78fd4886b189c21a4713a89e1c4a122c24513122df24c8c5510aae2e1a4c4c55318a1047615c811d128d237646e85db26e100ae2f5802a930b11244f349618f9226424aec37d19051b562cb86d4909715a4262428d87c2212a06fc0df05190ade32482b6928b006400089f4926b081452547698496280a1b1c22d06c51d0e2f487428c47162431140f78f721da2051c0a301ed1e0e247878288e331242a48c4e886f10dc23844ad920216a220ac415175e2ec42a38baa886f10dc256491b854a168247dd0171f023d921abc357161105266a0818e8273052409c802e882b10542aa854919e523ce1e282cc9187313c5f583671661035606a818e854b088c15242b7856e4a1a45dc2b3059122de53f901885d727f417548b3a1f645bc15c420f841e0e52452c85109521a0c22148819572154c574484d9362155c16842df8e0a05546b384e681330b7c04c8f550bae3d42421c341074e063a256c0e109590f8e1f182ea88e300bc0708470904f1124730481d9dd23c142278e2c8f8320740024435886a116a20ac41519f11efe62b8c4f0aaa2dea39fd08f09b51c9e3e887268e37341c22d47178b86440447d471393be29d2378c4e922dd1b86a278b111722441c5cb46df8c361a54a188a8c8db319b447946d595161f2c3ea8cfa81c303844a2464da0aa40742278e9c850b12ac142461d92ba0e3a29fc66d0cd62ef2279c181025d0ec648089be86f3526c12942df813217942ed902885a34bec62a411982323e4215fd2df20de334a107c37b06f20f9a09ac141226904ce137815f026644d2098c3071d0a396c807844d2051035632683b102621eb2008c0d50a1a004206ac2bf01aa0f1c27940d580220afc0a08011057e08aca5082df01aa201400882bf026a0b4489a8447152605743f5853e81ab004415f822b07860ef416f94a10a0e035400882bf078608ac10743b5a8fa39ea107c20f29423c9216fc61d05a30afc008814100220afc11594a105a20ed45f082d1076a004415f822b29420f0c7ba40d59d6e03545b042d18daa0ed436c80010032004415f91350456219ca508a1305be0ee416846d9876a0afc36a83c305bf000400c8011057e44d4115914510ce2a4c4ba908b026a1a2c9358a13197e2bec6638c9f198a3304ac1877905bd035606a83648dab079415f461d826a56b2296c0510bf21872279c2c30fba04d491144058de2007400f8d56857f0afc00092b30182101436a449586520f5215fc135092a0afc3ee8d0a88f7300c6118c1d03922b2a15fc4950022000406081350fe23424161922f0f8a1fa428582bf241a11ecad682e91d6e4bfc8f98c0a857f04d40008d7d057e56b224ac011080a04d424a447b88f6308224ad14515261fac00080c1003256543f8849921ca1a8405085350c8e19e4af4853d1246132c2f744058022101409a852d008a000450692b301362842202c00128a600444ba84972bde142c2028495057f000409a933f00221fc491782bf1ee9125600881351526000499f849712ea57bc28587eb0a7e141c2be856515fa11ee5b68c1d106a306a202c1350d16125215fc2bf1cf50a4633186d8846f08dca50420f8456000400c86e0839f490460441358022141c09a4161904e44d209fc0a3109904d62028001018200440a0813500221a740e78405076a0a440cd9145294225d454981611b1a12b46b6880508f504d600080110d3a1a7c20280c1052204fc410820f02c204d44f583bd2749101600881cf0002006437080110d3a0a440008405083625d46b6441ba566028420d4405839e0ed434f869d002200049ac9147033652840b089eb274a588459e83ab0b2104d616181350571080614c8ecc839f004411581ff076a0a4434e82c32c420ae40e783cb07aa2d642c7915909f62cf20e7c69d03fe0a4416182b9002206341da95c704021a7c86c93a50e061b7c0e74291802200041f0823509e60ed42028011046a0af41f0869d00020a444c28a9f09f609748a289751b1a12b45f08aa518bd0a461da95c700220af41f0869d00020f141e183b70522588486c8d79028e2a5436491e7106d1016008823507c2000420284f3a942057c5544405880a0ed400882bd0d3a000427d84f3046a0f84a2980c1142605041e383b903aa25d41688d8d095a2eb2279c3c3018110161da962100221a7c34e8001080a0f141e389850b8a15f427d8499014202ec9598017098e2622202c405076a588400884fb167a13ca370c14110ce066a279c3e1057a1a746c884f28ce7060c22f44f384ba34f222fc6d7256510161da95c7002208d415e83b705220f0cb1083e109f6051c0cd914502b6363417990d9096a1b243398836876b142c00841fd8e46175c202413b876a117c279401180221b84008813b1b324a8c161413b8276141400841938df2430209dc0110dc2064c09d80110fd215c42d281ff03fa))) (q (q (ReplayFast.packedGroup 6 0xccc230415d886a2e8a0adc9b116d905662e385bf0c69051e69382be828b2a1c81541379f563cfc14c8ffe81333ee414c8f6a810b1d0431c407781fa021405680b3028201dc124826b116101de286850b010a02b40598233028213ec0008077033622c40ae85c71f9e256c4ec407781f202140a0826700ed021607e850d000226540ad815f010a17342df824f00f2150452a408582b6057c11983e50dae0d944348147026e0514042825b14de13440d983af00d239ec26b809906fe24d42858507090e05bc07583f707162c3c1dd83a502b10ebe1bf9159245e1afc3fc41b3828a051c0af81b305850d960ad815f07ca1cf44ea82c30ace056c11985070a1652841ad84fb0e7a0d9458d83b486cb0d940ad873d0586057c1f289d501f208cc283850b29420d6c27d86d7075e0ed673d95aa875f110c1cd85c126220ebc14a436582b61cf4161815f07ca275407c8233212e004c0d942f388963bd20adc0fd02b50ba617489910a650ba66408a3d18f9056e17483e102b604dc0a2814708d608cc0b780010a16141c286818309aa135c53786d7090e21cc31c82f301320f8407583f713aa55641c581bd077605660ac85ef17950bce00084870c72531c32695ad060a333c4d2901885d311ac0ad81470d8d056e07e846b0a1a141c285915f05d2000415d815b008e18e412f85b728fa39ec1da415b88d6142c283823309f60ba41b282bb0a1a000431c914507c20ed41e283b722be05740ad897502de0fdc1798e7a876b00044ec841b15123052179c63927e251f42e98405114a170c23689710a560bcc3648837086226244f2884d091e414a1b2c46b0a1a141c28584fb05d2000431c915f02ba45144ba823300020aec1fb83651512171c1da89d886cb0d9473d854e86cb0f8427893f128fa174c45286070142329c146876f07a50ba607e86e108d608cc000915f228a05741748249008e228c04f836504be16dca4e8d6086cb1ecc8428aa085d311ac286850b22be056c370850712ea13ec0b780010c720b0c1508079151231c4ad6836505d23adc79284b50aa6134c4c44365800218e473d836507351b8607e846b0d8f0004286850b0c722014ad6850718e118ae01b93908bdf26fc87f8d1488d71434285850706b60fcc27d846a8b07260c2c1457f95020f520c3c2c5030d153e60a841b97722db460f841b18390e6e58d82b919a6558a0dbc5e3274106ce1e583a9036606dc1d28b3b24e10e2e3c0947e86cb09f416780010746153c15d838b1d6e0ba4363839b06c9153e1d18a2529e504be162812e8a830fcc15082c28a730b1467f45339716154c6484527858a29ba292c1ab225a0a543b5853889c7186ca4d446b80020e2e638838b08d632d481c438b98e211ac747944f17460e2c608446b989e2ddc6068c4d0c3627ba21ad44f1a25106e33688c6882b3d9c82982991f690fae7538e310612392a1ebc8231192487ca7c94d08717168446088e317ce247c1c543458e3e10d410f8af6861b153c2aa8c4485cb085c172427183c20f5a107c5090a16083c848423f8c161112107c23f0296142427b850b041e15fc26d84b109320f2405880b9083606fc281835b088e00644d9870f07ca0b0c33e82710c221154313862b10be273c1878cff0b22105406386ff134e0c341f58345086b1c7c4f38b4687d70c3410f834581e205a4472888b07d6280c2898c0c861b0c3438f944b16062c142a38b06861b2bd457b854715f109c620d82c30cfa26cc1f2823f041e02c400c80b90a121c3c28583e70296116c1de830f19fe09c43a5420f883608fc0a581bf0a06142428584f706b6111c00c86a509c60f2426d84b1041e1154313862b21b226cc133869f0d3a0b0c35e84c703621d9c2a0859118f60d041a282b9018e26644d38a1115a60c349408c0c841f13dc4bf850b08361424107845b2c7e565411f814b09c6136c00c89b305860c842f7843522de11142e0871721de486a21ac1d5086a426c073846b13be348a271c1e5047d11ae94488d288370f0c11fc46b0d3e08fa20acd510a6611cc491423f8182106c060850b08d61fac284820f08b61074281823f10661f743d787ab0f4e13dc1ad8525145a149c2a184db093212c414982ab025e053c2718d511626105450d88fa89c720cc3708c0d07d6222446484e318791b8637083eb11122234464881109c61e942aa8b728f4b33a494a8b008dc327ac2aa86e08a4f142c23587eb0a12083c22d84f70f5622cc060841d0a0620cc3ee87c505ea0d6c22387a51006136c25888fb232e167460585271811200e060850b0a0620cc24b880311f7142c28188330a1213dc1ad8c0d07d6222446489f5188a586c5bb480386b6465c2ce88e111ca20b40b4880321360b0a401c80325262e3c94a8abc90072bd494a8ca88f4b121c2b288fa8a4b0c3c060850b08d61fac284820f08b6107428188330fba1e9c3d487c509ee0d6c53e8803033a08143d283591742117424b84db09621494589841514362ddca4583eb1112232451589f48a4b20cc4e885251c362dda292ccb7196232b465c87550a4927468cb91d313a128aea68854f19d5286e50d83eb11122324a688a2b1752151c5d34a2b8aaa20d46764a1b94f232ca459d0d72bd250a416185b72bb222ca3d2c46b0fd626ca138c5c104e24c4414a85228c133594060446b8032) (ReplayFast.packedGroup 6 0x161e1628672875f08d41d7456980c252ea172c21d05c9151607e90a081bf1a0406f41db808a02ec0ed82c510e114a6162878c8813092c204417d8baa05f2270cd350bf50596116816488bf0b1422f44df8172038225ec21d0aa64752259c23b0aba1f92254c0770719129e0ae8ff88927173471c8a531e4d06f61e181bc89231ec43d48c9a88cb03cc40986988133026482b4039806a00e47164345844e470c1a24031806202ea231d33b07050c562f5831488a70bdc7ed44518bf22372213c8d7002110963758688873715c428b40639636334c031839a883b13540f086088823104495984d5014212640604353a2de0d4a208c14b04b50f3e0b38350875716dc878437fa2a25834513437194922dea1aacb3717e20d9c62b430b89aa169215bc947058d08ce16682c30cfa0ae2104c2ab142d07de15582c283df07bc628854b185507be2a288aa800b00145e541a7894e0adc2544157840a08243da4133914e0d52076c2c50d79035e08a89868193092c4fe8349139200ba05ec14b065d025e388961707560e8c37b4071842e4db202dc65f0f350016002850717a900160028bdb0b0202f2002c005179a01dc5638227109a166c46f88d111c623242868bd909f62f4438283cf17a615a405e4005800a14345ec4005979a21341bf8097020e06fc0b78005102a22f402d885b0975016e5e68077158e21341bf8097138e270c038805a812f12c40df816f000a205445e8077158e089c5e990a9125a41cc35780d717b501c60ab81ef03ea1f4408381bf02de001440d8917102a089c2cd88e502d2237c46888e3123e01c420887ef08ca03b4908844f0d8e4ca2038c4df029e1c143e8859b11c6247c454845108a61864036813316860c2c09a405b8e0a1f441bf8107096206fc0b780050e76226440b8875102a2f3403b8ac7044e21342cd88e502d2238445788e3123e23244758587138e270c2738427034e41cc5e980c900b6124c0788071012d069e0df816f06fe001440a88bd034e42a425e41a797b62f3403b8ac7044e21342cd88e311921c142738425084e1f441bf8107037e05bc002873b1132205c43a881511c222bc48f88eb0b0e271c4e184b3019212f436688ed08c6195c24840c9882237a43f7872b0192069c1b888388267166c47188c911be23441e784b30eaa22a40f781f709be14a4311845108c617cc47640bd837e05bc1bf80050e7621145e68077158e141c5ea8227109a166c47188c9028208ac22380bd0266132c30a901e8267347427d8bd10a1a2f640df816f000a1cec4228815220a41fc0a0822b00ee271426d9025096226b44b78b151e9e2f1c4c688e91f1e3f2419e95cf026608ca05ec4fb17a214345ec870500ee2b1c113859b11c6247c4648d47017a138426d40bd8fa22f4422386c9265237f4224835b24822f1ca5080bd113e3d621bfc14100ee2b1c283850d09f62f545ec8bd10fa258e438288e31192247c39b835b03321cac3088a29083a49045e3837f022d1cde5e68077158e141c5ea850d17b258e447188c909f62f4438287d1109a1cdc036805a8e6f05041158447026a52845499145029e139c20e8a290c721cdc008461582822f34426861509a63bb230ac6c909622f3403b8ac7044e21342cd88e1115e238c48f88df0b0e05bc0df89c7138600140838815102e22f443a84bd0dd641cc5ec8bd30fa2216c25d93291bfa1c1430a861906e223b43ad846311de18fc248485b896613ec5e844bd837e05bc0028815020e2f3403b8ac7109a089c5ed84bd0d5e216a25ec8bd097a1d5442dc6631395138625884e509c207d422592d6909b15445ed83c723e62f2241bc025002a0a244a344ada15e0c1c256889882570c0c09547c38e4a05e43e1480f8bd24e4a402c4471c690eb648989d500ee0cf42fd83ad05620aec1c98394900718e48ae80108ff30c1c4d547c58bca00d49c747c3a18e01fa3d7c05d025119ce0c686728f571c4451147a583c21e3608594468ce701dc33947878bd634ba0c2c18517291a8e01f94690c8a03ec351474b8f521fac30e473792421ada1a2c0f107060d1238fc78d0f0e1ad46c34717811e0042370c6a505e11b4e27585d2857f27fc3ca41bd876e06f20d7c207035e0afa363c03b0bc62d4a35fc0432b4d199600080190e6e26a401683cc841f00041074635817202c4415416d8d0a05b21bcc36f06f1187e10f80750fa60dbcadf91f48c0f571479145ef8bde1f5478845ef989a1f3c62741499e5e05222e6cc0516520da45e645c787e60f9a2dfcdad173900a683f8028891b406c808848d202d16d6247903a8acf17744308863220a23f42da89110cca184c369454f8a9e2ddc6288c3d097e0c322a7c54f0aaa152462184bf1895153e5b98b7d097e17d2299c80f01dd14ae0c783410f8513ce18094208117005c00f808a839f073c5ef44f189da145a25ace3b187d042e03b810a88e301ec8978d2888d719b442d435999ee0d62230ce631fae113c7e3443f8f42524a21acf0520aa0c247b344319f3a3a6cad28f68818b181c062441b80ee0004517807700022d32206c0532c29101627a843e87cb0ed424c43e18b0a10340c743b58b8a265c3ca43a5a89a187a1c5c1d309e50d9618289a482bb0574ad542bf948e0ae2133cb6d033e2fd209ec13d088508cea50914514c906ce2388b7a8337)) (q (ReplayFast.packedGroup 6 0x85435d831b295603f4397816b0226059c1a694e1096e0c7c686845a863f00042f487412a210bbe15d83ca842b1aec18d942b29561cbc074c31f07760b3418f878f049e03a425b82150cf21bd2074c0e90f121e3c18f933f0be21fc435d831b05de0e8c12785e90d3a1644409834b084e33da18fc6bb063603a42f882f085db10a487840e98d760f1c3c483c90f1e0f0418f82f105da009400f81630a7203a425b852b069617ac166412ba0963da47fd8f07203604ac74d45eb8fe200440358aa30b6903a615980e911751776155828e81d319ec074458d8696183413c801f0ded162e07c81648b130ab4a9d4003800617ca0dbc003036d025600180948af3000c41d41f9800607e225cc00311dd12de3c78789031d112639d82788867057c351442d93fe1e6a215c53907a10a462f486b50ba1000e148842d08aa000c208c6032c050a466ec8291000638242088d3b086610aa148c4491a320a446f5803f00be066470f44499b86382422480031aba104469d8725108222f425c842a889344a40014433abae24e2216cdeb0523000c2158dd9052212e42088d3a852322fc450829110fa10cc001842d1c12501426b8d24885b10b42088d04852322fc450842d1a320a4445f88a10866000c6bb94051c1110ae2658e008823135c0014291889210ac6f440039bb2104470a8e0f0b1a35742c5803d0b1212dc8d28003090e0a442f58df71a760bfc05085791b4a01dc18e458d8822383c70a8589008e132470084b70b1a000c69d95d51bed163601d80470b1212dc8d28003090e37dc05090c28823385470785dd1c0a376424795db11b2226485b8955215e00dc6ae8d3b1a3203f4208458b89923802219c58d0b1610ca00dc5e3003643f444a85ad211910ae85e842a90fb1124215442d8b1a162c029844b085921ee06e8164868f0d3c1a3801090eb54dc63f8663192521c62f487410c6521a6245905290c75654860486180ee1a9242fc7b32c5e214235ec3932b8d087e50f814882ff01d410f88e311ca208c0b4817f03ea1af242dc45501ca1164008484d8cd648da421c73b0eb51a5e32f869690730e8c295481b94b2206c78482fd1fb5206e17f89588ecb0f2c3b28794894319ec25042c581fa42e404d809d030e2e52096c2c50259074616281d083bf0b140ef4247858a091a40bc2c51ab5205616294de884b0b1421240d7858a035a064c2c50191061616281848f4b0b143d2413f858a04fa1d6c2c507591c7e162871e8da70b1436942b5858a0ad2332c2c50cc90526162814882170b14085452b858a14aa09ec2c502790cfe162833e87c30b141f042eb858a0baa409c2c510851ff6162896a81ab0b1406a47f7858a27ea3f7c2c513c11f961628d2a8f770b146c647b5858a36aa3d6c2c513f9059616281648c8f0b14323479b858a322a051c2c50145174e16285d289fb0b1427e46b9858a1ae23c8c2c50f211e361628a668eef0b1451b4775858a2a123b4c2c514e11d6e1628a448e670b143994739858a1ce23aac2c511711cee16289208e6f0b143b4472f858a2752395c2c50ff9072e16281ca832f0b140cb46f7858a1eb236cc2c50e5d1b5e16286d68d6b0b1435a46cd858a4eca30cc2c52115165616285948b270b142c94591858a16422c2c2c50b0914861628520822b0b1408a4059858a016224dc2c509350e4e162839285030b14140418f858a063a2e3c1990b8d11ee16287dd0ec6164a094c05f0251056e23d815b0c320ee45fa461982b6307430c8acb044e11ec61185130eae308460f88e1122a143c36783c31795056e30c8acb183e308c60e924702b5186660e8077164e088c23d8c1f18461b542d088e512120aec30c447b983a300c23d80771eba513a363cc17241a306a360c2f706063b6c76a84491dad1af610f925c8d5f2e8c60143f9858a1eea1c5c2c507e60c8c10486af07f216bc1cb838b14321342357c2c50e060e4a1fcc3f903160e5a21fd1af0c3610fa351c2c504562772344d19d0ef916d616286a28913111c4ad42938b6a40fc244904e834f4b7c14981a681cb19ec96f80e48ceb13dc8b74471858a11c231fc2b12441055e16282a914d60b0c1fa83f702ae36722f9c3df0db116a62279052880f1c94422890106061c8c3bc85a888031c8c78443dda5524aea1d2c5e1080d0e8602880370bb217e422783a4825b081c0d8812c866f18146af42a38fc6488a123c3e707f21fda0dbc3dd0e0e4eaa0a9c00100ee2cca04ac5dd0d5200cc0db88f92aea1ddc3ba8893012a2252069c03b036d025646a8337042e4414279819f11d21aa408282470076100406983a10c8623b404a86890be61b0204ac04d012a1fba069c70707ba054c08282470076100443e887f10f621bc48f81f911fe4fbca5f80d30be61a3431f82a30ce91a66227964085a30b446114689ac3a249ca5f4471a17203f40c241b7836e006a201c44d00a611c20efca0513aa077a179c2f31c59034620180d08d03014401b844f13c61984a1d40c3808e030a339c65f17b5195e8eb922108b5080678382011d7100e601c8eb900663912311d1b717f5186649e8bb883a302b40e8882b13a9185612e91291445182619e896c8bd7178445e89110bd517ee18d935c8bd7198c5a1448ba07a122c80c42918612177435390a9117a244414841c780ee071a0abc20702ad) (q (ReplayFast.packedGroup 6 0x23c0d9c2750b2e06cc3df8c5716f60b2c629800115ae4b6ca0a81f1081e2382165c1b318ae09d434b8b7a836706cc2cb83f10bde314c13a8b7b043a168416588ea88eb47848d692948597223c8ff83bb182106ce5ff83f118a609d45bd81b3097a30ba147d4d521e625420d9c2cb0fc215f413a8b7b17fe0fc4629859709fe06cc3b183c508ea47945ec8261051e2b5c92a8bc309420fc44568c52851f2ffc15d8bc3051e09fc2a08f291f52253418280e91f7113fe13a8b7b033e165c1f885ef18a6167c49f8ad700ee0f1443544a1a41a30da1f8c00115ae0fc4617827516f6154c86d8c110942255c0cf8760894309d45bd81f10dc90fc60008ad704ea2dec1f88c37252a05a4445880b019e47a460883bb17fe13fc3f943f180022b5c1f882bd17861e64624876309411e6613a8b7b043a49cca7f880c8ec30eec5ff44a18ad612821f8c27516f63044161959f241a312213ac2751822220c1f88c5684eb09d461783b9078e2ffc62b87570f96198c2a893331266239c1ce8ad700ee2cd4111884c873b089c913427584ea314c0008ad7078e0af41dc83c3044e315c5e18bff17b209fc05c8a7304b649cc405887912960e7213ac2750f3111be15682950ec2063a13ac89b17860aec56b8227045e02e40588961186e039c96f909b04ea11bca4a8cd2913746dc1dc8bfe91070f1c165484d8f9655123f9c2bd17851e661e38c56811f023c62742cba3e63042047c0010a0615c428384f5166a023c620815500022a6c6108ad708161e6461b835b20be2c6c008405b98ae30445bd8c53109a226c61082cb00ee2cd402d87f28597314c6088ad7282e32ec843888d186e30bc44181fb1892484c94782ca9137140c426c84d1821016e6088b7b00b6213662787bf21b5016e6088c5718a6088402d8ccd0aae19744fc923680b7304462b8c5300b630dc32f884c80b73044629822103f6016c624485d90ba2cca435cb35152e2dea42ecb350c362c9a427c4f51659203e5998ad500ea307a3ffd2cf17951a5e10e85550cbe1a5c3cf965c8fe7353ca0b476f8ede1a12377c6ef10ba1d04af147ef8a1238e2358c6b10ffd1eae02993228eeb1e8c2cc4753804a027c4a345e58bca178482b47179f1a2634804462794da296a185c7ed047a0c2a229c62712c90a4634e8290888b114c2e740e180d21112054c0e1005e02a442847018fb6171227fc85910f221aa054c0a9025d111622084ff088903ee38888b480b3007400980fb01fa51a402c46378c6e23b2212c7db08490c0622780370bbe213c83f889b11ea105c3309604812b0c0404a417f82fe4c32365d1570e4d0fb623783ec810b109c04246b98d7201dcae745318c0614c200dc723003515e6026804f0af11ae607e91428d13334caab42f1804a20dc17846378e021d4c36587c70972506a032d0d900ca36cc4898d3c8a631154a3e452585ea592c40d44838b2618da052c4832c5e14c429280a48c6b1eac5ce462f815a20ac29c44e1867e1f920f7c1ef1852138462543a7831e0e9c36c46298d7207743f7431986325152312c0cf0af1114e18284528c173b3c75d82991e19177601a8e9a8a4717c404889468a2741fc8828d1125a5119659b8b330cba2ca2215c22708c90f861d193a5013e2a642e485dd05e252ac3f2801702c61cbc4b443538c061fca149c6a9060255d213ac60f00d21cda0ecc455101d052e85884450c160d4a096c5130f961a2205ecb3706de304a016c35b017a1814016869f06b609d41e1892f0d3a0afc09686370bd2076438c94ef031e446c97094f7029625c44a141d9a536145a096c4f7005a1a7c13a80010d3a07741e18a3f0c0a15a400c812d0522134c894892f003214e431a834f1c72191c1498cdc825b052c1ad83c3058628fc3028569125e04b426790d9065d04b60ec812c84eb00b434e869f057e0d6c5ce877517de08bc1dc82bd04ea353430287fd2b1207640e9812c84eb0d6c05ec545002100b634f869d0c4a22840008019005a18a405e862f011e0d6c1f0827500210f8615f82bd079902f621583c30002006431286290d3a1a7c450818f0ece0afc1ad82c3017a296c21183e10a4502f61ad842b21b21d0405e86250ad20d2429c442b87861a740008019114200b431282bf0e2e297ca4e842a8e2f00041ad862f0e2d228634e87b107f10afe1ad88a10dd6056400083c7057d0566450850911420d6c1e38327079222a40ac835d0e6a22ae43e889e91530f2445086eb06b60f1c3d5c7ab06b90afe2c087db0f2a0afc00c88c50599228e0eb80b3015a20ac39748a187920f1c5ce489f8d72058c432487d802600746ca88b490d7067c13f91f69077085c1b694e28fef23141fc479ba74e444c97c478f96f22dc455a929116ed1e165b28ac717ae2f6c6a98bd28e6712dc68b87328d4700746134679979a19845eb45f398ee197c63a45eb844a36da2c4c5332c7113862a88c44825b04b426d427584ea1384655452b84de2572231c7d108c512361f9830f0f0911ce2478f6483b71fdc886418d86062b0a0c1c293091901860c1818d0dae00642c381db00c221aa214c4731375109e22c80010b690d361138d8b2c710c7e2f190b68637162436c80250bba1eb210ac09f25a903a635d831b29561e4c3c78789042a03a403b91cd063e0d340b5872e869b020c28b431f81d2) (ReplayFast.packedGroup 6 0x186c61f8189089a5342091c505011e4c4c03b80010246311c59783791815048e282808f0a064c4c03b8001090e13d40c9812312f62cb42328b270e0a08648aa80b3104a18ba10cc6df02a5048e3e3838106de048c444888b187e247c484865d2601064e0008639181e197482941238e0a19ba078c54303260914078800100ee4c4c28181230a96155c5ba8b7916122dac5b684b313620de404741238a86064c12280f10a064c4c03b800116fa2cdc609854d042e312c1f784b3011e1c1405e82d1289503c60c982450a8603c4989812281e3064c122855707de141456c8543011e4c4c2838c13166e02f43e9815501e20f740e0828481e3086433880f082472dac2838b090a0a0fec04785031c762db2078c0cb019e0dbc1c087050312222444685eb289601d446480f102465342142c15507b208640fc888d070206ee282808e8327150c217843303260a1424380c100ee2cc40dd83c517aa049414e894f166212fc61e8155011e0b2c467882910750a760008c4d0cc201dc59882170ec606ac29e8bfb033a07144178857053a09fc22fc2bb177d06ee03b8b31042e00046268c0d23fe19844a48889111a221c61988c910de20c442a829d04fa117c0ce81bb038a2fec08f812504fe2f545df86f9210a334c13184ab011e0b2c26d44ab8ec61f6c27c8685187a0b8c9858bea88bf000462691ff1112232403b8b31213e0b2c205c94f011d0b2e25884bf260a30f20c9c7df0a8647340c941b38002054c25a8c0e832710cc281854d0a86117cae685430866153428182cd08be064c5648c030a0e13d45928c09081606cc603419388be141c0c98aad0a0e141404787d305962cac06792388327117c27a8505011e064c5678e3b1595064e27a87630a0a023c30f8c190ce2064c5e5445f98362b442838b2f00ea4c4c28284f51816023c0c48c3a886710bc5bb854308664a84989808f0a062db455a85071612187c5b54433885e14145bb442f8a86154c2558763085e2c24111845f16f25334471891f0106023c21986c90df22d941b690810f42328a22fc083011e267c86081930f461b2425b8b650dfe0db43659470885f150c255855300ee2ad4217808f0ec6117c0c98b652cce2dac15e81a516c5117e2a9845f0a162db222fc55316f2150c2558077156a10bc047876313623364219c7950fc247cc5b5442f8ec6020a1fdc4f516e50fbe27a8c4287cf0fec1f343918aca48b2186c50d011d05ce37c86f3011e4fe434589450df61b9c2e880010d9210bc0b98e8f0866238c47088eb123e2454447872725e21e74186839107de304a1c8c6c90efd0c362a7830d0bea2fcc5be430d8a861a2c4a284290e2505ce5bb8c0d18a20e4410d85eb0f3a1edc2ab830d12be05ca219ce8f0b410e46606958318790e263a0960319c618042ff84b6870b027c0a4418b82761b04396418180ee062c0c0845e83d31bac86088c510c503c6466881109ca07d40f480f086f718e482941cf877a0d6c2838077039e15b40e7838906f60d6c1a6c2251b36222448f88c9289e141c1a68659070a113492084fb18790e161128d9b111a2044077434da89e2faa0e7c38906f60e141ad834d17be01dc56487070a0e30343e8930d2aee238c22688c909f6073a1a6c3850a0e30341c4837b070a01dc56487d1069a4edc5db8147180d0e261c4808e817f172459e86468123000402384c5017e026c050942d12fe436412d8321072202441e180190b961fa486b82c3046616dc13c8433172a179c0b586288bcf1c6c28b45cb8002096c04890d9078634222dfc87d05c116d63ec8a68898b096c0488317077a07740f28047000251a405883210786436486b82c30b6e16e433e82950b6a251c16187f12b2a126452e8147098a12122dac2af0e761cda048c25b0642011c000933f0176283404d8091057a435c1d58011030e158a048d0d9008e000450680910b6a2a843d38d088b6b000486c87dd1a1116963c185b312c5018603b80608b1b1ea42c64243806e1a62068c24301a112f63d884bc856b0aa415a456381fa444200ac0150ea5021622c80848a8303a42f341d98c0607620acc00102b1102600986a2870308842b1418581fa061204bc381012d019e033840886ff58241bf416d82da063a27fc5e90e3d12f63d486d289430d6c2df447986b6274a23bc0fd0ed110e607e85b487c70f8c1a583a685f70bec1838eae881f3c247ed82f910350fc69b88724859700040d9427580ee0e520d9c7630cf64ae4860847700321bd423d8774827306c433d8759097e4ff429d87b10f4e11e4af8813908721d9cafb897082a32cdc56c8c390816310a047c1b3189e023c3f6823d059630bc1f88b7b081e314c3308275166a085c0a88c570f9258a4624855d0b4905460d98c4f02a2023a207c3f100020b2c06043f18366313c528808e859706cc62792a3011d09d60d98507189d023e0d98c4f0a06023a118c9f91c9d023e1188c11011e314c0d98c4f0af62dec8ff888d1022141c59a92a115ae2a6c0774231811e06cc627805b0aea08c462b85a509ea1e9c2e58c4115ae09d405b8c2e84eb06cc6278507166a0554608808f18a61f5c110906b110e245444488c90cba23c47278c490f4255549fd408f8366313c0478b7b0af6315c94c8c2f1822000456b82250cc64b9c9ff8c48811f304400081bf0182))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2443f88e71256433462640278366303c15d8bc102a608645bc8217012e315461686ed000a08941db802717f90896002809718aa08645bc81b3181e054c03b8bd710da5314417883110ae24ccb0c846705fe0c141f98fc1063a3b7a10cc1b3181e0ee45fe809705762f0413f80b703ca4d4461686ed000a3eea04bc1b3181e025c1e38b78812f054c0d98c0f078a2f5c09281bf0576042c0d98c0f07762ff45e0827f07e60f145eb81531dbe59441af86eb17da063438880970c2a3ab20fbc50909ee023cb28931b187d06ce1f481f70a0a140c0d941f7a3e631320fad06d0a8e311a0d9c08f183e13d40d941ef86d60c320e9c013003a09bc45a41ad9cf6111c21c419381fa39ea0c4c18525a904e63f394c882470a544a3411b8aae439a078c5cf088a51b2056c81b081e0c1417d408381061c8c75281791e1d020e78481791d5100160788123078e150c24380f1024604e4161800500ee056411680db07820f2408d818903260bac04180ad02ba096c4bb881a82bb0a8403c8891096d020e0c982c301b608b403b8083003a00940d68a15025d020e3dc87b10f52064c1e0800105860a8403c815d0eb63584041858b043d05763d8819301060f24009908307820b0c06d822d05d601dc0ac80010af607bc31c815d09de33440e9859483df1ee43d887a90782036c11684f7043e0ae40ea884283270f241e082c301b608b40c987150fca07bc13783ce83df0b0c1508079113d064e16182a100f222aa0c4c3c907820b0c03b8001054201e42a18797072e1c443ed86eb015a11bc44f82c304de4dcc6b0411b81e2048c2bd965f17a9001607885430246001416182cd054201e424381390d4a0f24138811b03d20e5a08dc1dd08ee0afc33e87dd0af61ddc2128011055e14e408d89f709dd046e243849b023500160788123079203c409182c30a86121c09c80051b0643e40738cd321c214e42e09636800b03c4091854304b607542858487059a00142438861058619f41e087dd0db20a8403c818903d241a41c78a12831308ac0a082c30cfa0a8403c84d102be07dc15783592bee520a09cc56f078244b416182a100f241cc09c818911224dca0c4c22d03620b0c00082a100f21d8c4258d610e76219209cc763059a132c86041238a8604e498980f1027206242a88123090e07bc94481931b0a0f0c5ea84870772096c3708478834b0db4047419387862f54944848703260ee412d86e10cc60fcc51041938786121c0a08270827306242a8812301e2064c56982cd034a04e40fa850d1662089460687cd043108960aa84f9187908666068509183a2cc403a924c83eb1bcc3f1835b0a1a0b8c0168a0a827303c40d28487032606242a88123027207d45198eb70d3620820fac1890aa2064c09c8c1d011e03c424381ef036230340918ad303ea031c10c822b09a20d3210ccc1d011e303430f8b3083eb091460641398a86121c0788123003206242a8819303de303456982cd048a033c61981f5027230f20fac1890aa2064c0918ad301e2303424381ef059a0064112821903e909169408ad28433142c519808f2512303430884530ed64ff46508c3c83eb142c0478c0d166228cc1c083d7111106962a180f1024606242a88193090e07bc60687cd15a608945ea81a50f3a1d449fd93fd096207d436e808e83eb30f46068ad30a1a49f4598888902aa232427241a5832606242a88123090e07bc1668c0d0f9a0f6456981a503ea49f44468885102212e437f8219281a2efa10cc7e30cfa433c1e641f58312064c091855117aa3034569822503e906960c981890aa22f54091848703de0b346068ad3044a06940fac98116ba198c49441a58aa22f5456986630fc6199c3d08c0d0f9a089493e865111122214437887923d648e418282ff03e207d419c839f17d61dbc5fd419382460b3494d80f08313048c2a18ad903124c4c6098505011e141c59b861f0a06308a0c4c12301e2121c0f7928917c60f0c5ed818902820ee412d86e11b26160a0c4c0f102462f8c0c483f318a22f8c62a87d50326121c3768ffa83272cdc1e18ad9172647142848c2283132cdc078848703de048c5f183c317b64a2400c87eb03120d6c5c9835f057a0ee45f886e10dde45c20c4c12315b203c424381ef17c60f0c5ed8c5125120064352809107721b8415e83f3178a14940d286ef011d048e24381230312314403b8b370446000462a8be30dda34c415d8bc48313121c09181ef01e2150c2a884870002062460e80771662313467081b10326023c10c8c0d0442393c90e89490f421e7c444888b1866194441188c9121220543648695029e184427c8c3d09ce139422684b1243e14f41ad89fe8433000462682bb0772188c5df4193890e00040c48c1d189a338438e861b06f506260008c4d0f9201dc598848719c206c40c483c317aa1424047898103260004626893d08bd064e483890511922454165877d0ea214f20c4c001189a1f2403b8b31090e33846068509011e0e0444488871192245416581ab15221df436489812d162f52091c543262601dc00085030a0a023c0918c55166e304c1688378824703c4282808f0a86140c9898077000206fc243854b02462174357836f09ea0e0444488231192247c0c9881f1832307c4bc81550e0a06249829081257600cc8568da32151064e1c088891192) (ReplayFast.packedGroup 6 0x33f400840d9803203643af859081b35444b0682c7059a4b7c146848480e301543a085e90002076403884d309961b8cb0488712a224544b068c990c021264057848512160a346b0407180e20004090407181ca00040ec80fd00aa1d042f486c90c2218e4b0484d310e2544423491512c1a140c64c84990c0202dc05a80af116a121437c84cb121606ac06c814f040a083429e82b90ea201dc000808f004e17bc29f81830e5206dc4928be517ba2c845da807116cd060e1aa83572bf6230a06cc0d903721cba090c7412301039603b89b880ab01543a08389064a18e402a96030c0a098202ac4d301ca015426581c500aa0484072874108aa060c060867f078646349bc9232838b115416180c125be060c050867f08fd04860728055038a1d0406083c91382142c5ce8a1282232a0c74d40f79cfa05e477440e58002015422a87410bd25444b0684d32bda43bc0c1405588aa015496f87410bd20394a8895ed058d03964e0885a81a339147ab851d1d71015602a8741088e17a42a0912901a2406c7ec86d11ed1034689480550e82116422a85e901a203941319151184a0a9c5dd82bd1706144471c40e58a82111c01485df01ca3e0426b847881cb39147ab8f1b1e6624642fe83332ba2224a068d1290e8217a42a0805508b21154308845d01a20394014ce7d1e963e347e3803506660bdc014871681cb0d6c0088541088e03dc285879306b60afc5948b6f01ca085c26b89a10b064c4c63f8c7923ba31f207bc54106b6111c2858b2901ca135c2c1953718fd039617a832d1f02543a068c7410bd215041ad824b0c0a45440ab81f50b9203dc19b82bd0a161fba02ac74108b2115422385e901ca27047388fe31fd600dc2ef841700aa224c44e8ff1109219042a08fbd225203440ab8d3c81a33cf483f8f8501a20b4c6a340e58e8204447fd40558ff63ea486c8d368047134c24c4007888e008c30280550002006400391db0cee091202ac023000201543ee80c1088e04840728d9704aa0532090c5c50afa35a43ca4055804618142b485390c0a58dc016806480470a041f9844700020a0434e8019044a1f74161801502e2008c02a8001088e1a7400c87f70502008c161801502e20f040e78581045a4534114812080ab17c4060805503ff000400c87f72b8e1f742f481f509fe1044241847b09324b7c4cb40558b8a09c40a64023800200643fb95c7072e0efc9d2827f046607fc1068743004615ec2bb4023872a008c28b914d00a90a062238439002109fe301800105861a24119427189f6131a116c7dd0bd209141164261884e0042122c00100322314140422d8f12120a114d08f0c39001e00391da844b170c2e485bb0eaa588210cc30908a107de80c8f8d278a39f20c0c1e1030214a20fac69f052107c617282a5156107a60f4832683df1b649ed80251e5e08ca0f4c0190b0207a20e4c2af09a211220d9c0fd042905fe0bf88271ccd05fe225844f1fa104761e180b9023a0b220a9c3330a260dd207bc0f719ee2cf2093c101024d031e067866b0855025e2a2845912f9009e04b8c4d004e2b540a98c55244a054c62a8097189a009c56a80c70392303a063c0c707862de2063cb79018e023c04b8c4d004e2b545eb81ef045e05fc1ad836d06c22ccc5f68141294201b42c4417f82a631545eb80c7011e1b3c04b8c4d0f96009c56a822703e22ccc0bf8c1f286e06ca0f8c0c7011e054c62a8bd70d9e009c56a8097189a089c27d9437187d07be0a98c5517ae031c0478097189a303c0f78229166613ec61f41ef818e023c607809728b63132063c097189a054c62a87cb004e2b5411380c7185a1bb4002884d244a23844758b79122a223c2d59333181e0ee45fe40c7818e07c40f740c7818e07be284815318aa009c56a8097189a089c0f7851f01e507be013850d101d031e0a9802715aa025c6268c55018e03340678bc1186a1a1c0fa802715aa033c61a80cd17821a1c06381ef20da311a0f7c097189a054c62a87cb004e2b54113859d11be23440678c35019a2f040e6d28f2421054e01382cd078e054c37583bb17fa2de40e68097189a07bc2a48701188d07beab28b78839b009c0e2c3c70181054e0a98b330a16054c5998097011e31340fb8bd7038a0f1c60781ef23d907160a98b33004e025c0478c4d183e073461681f717ae15f456a85ef261a23940b488e1105a18e41138b792cce303c11a87e12526118c2c49295188e031c0f8806d186a1d8c23684c3038a48148f28d89023e1f9413084cb143907de01388f2839b009c4798097189a054c59985ef17ae07340f78c0f078e0eec5268b78839b009c24380c1012e00142c08ff707e63c720d9c4f7187d054e0b7815318e60f14b28415382a6025c626808f004e2b5430383c5181d054e013816f02a60c9c04b8c4d10da06cc76f918f03ed06ce04b8c4d004e05bc1938b7910da17bc56a8227072e0eec5fe819f038a43cc9864153812e31342f78c1f004e471456a409782a615d404b8b7882a74c4c0a94097812e054e01382cc812f06fc01392a30181009e10c8b79012e31540d98c0f004e054c2a18555262631320a9c1b3181e08940e6882d11c2054c4958c4c82a7054c10c8b79042e025c9378c54839b01dc10c81b3181e0edc43681cd16f108960d98c0f05762f0404b8c5504322de40a9821717fa)) (q (ReplayFast.packedGroup 6 0x2447b284cb010f00cc01080910d1600a402fcf6b023e00ec3c185a50c860bd4a4183e11e5100ce3088091298e00cc2238128806718440d6402181223da40148251004208641ad8001003200cc008803f00be115c3229579005e339c05d816f02023c1c0df830314c100ce0198447089e1ebc74d403384a2008410c803d0c221a2c08b9057146a1882010c251010e3fec7b48611020a08cc01080690c1e00cc69c90571fb20bfc9ba4233889e171c74d40219f3a00f43458b5708a2121c17a847103023a6c0108f06810f3da401e81050c221a2c0d6903304323fec04393c91731021e3458087130a3a6a10cd0330bee3da430881ad007a0414000868b07e227a478384871b09045e3088001006608cc22b8117083a3c1a08bc35b023e132c09540338c1e35340348f691ff6475c69c84d71b323f6478382fd064a045a010c5f900661a2c1f8852d08a2008410c8ffb02de0bd4198905707e64d4a119cd4d1c82579409a41058bb60412116c44f005108a61b88b08844b112c3d5415f935a26944228663076104d67ba8f5d02be0d6c21c81350b0e08dc638421785ea0f52087c2f5154a03c408783e281a3034479e41ff8cea39020fec029134a3d920fbcd031e0907d60cf81f883df1bb41e2867883b3440c2ef85d9001e414a0e7c5a91d35060e0c184da838b0a240a441b9806e10620dbd5930d2906be2a986611a7d069e32f8c50830713e488041738a32509c2fa854916f905b630d808e829f051400786e88213042416d41159d321c8c738410d86464242082c5d51ed103de2c2830f074607bc41c40a98d3a1a7c1d34029829e3ebc0548f4b00520bd41f08fc705fa0bdc77481211fc500a608a84d3029e3ebc08280a91e9600a480c8e7d269a210483f810d0c9e04540f285c90b7217040b680f709aa3ba207bc11f0afa053c7d780f707e635141e840f781523d2c73e803500521ba40a78faf1fc622dc4e680f707d20dda0b6c1e5029e3ebc0149019049a02a47a594532a9603ac2af8f492012298c2204115829e3ebc08280a91e9600a480c8e7d269a210483f810d0c9e2114480809f2036405c24c89771dd2045480e840712763f8c3548fc7061e0f8208ac14f1f5e04140548f4b0052406473e934d108241fc086864f0932405c80880a91e9600a480c8e7d269a210445e816d01d23f1c6f2811482db05b4376901a821b00a40a78faf27c204340b94105829e3ebc07e8d6f1dd208540df809f007e02a401486e9049a3d2c02c8105005d05ce15081f682db05b40548f4b005205cc73e80350fe2406c0a78faf05420a8c15482ad057a07dc008859920fe2104ab682f525ee18720b9c001029e3ebc0b9912d013e00fca128a31093105ce01487f10002053c7d7824d02da0a8c15482ad05560a2c41b82bd007e08540d787bd048e3f8c45a892e82db00a40a78faf02a70b0c3f58d430d4100a60a78faf0052350c38183f8805300a40a78faf0a8a1164ae39175153a061a014c0a91e96003c80e814f1f5e054c2e085ff0c0618148048f8d02da00a41508fe31b8e41fc420838b135a3ba20a9c0a91e9639f480d800f203a053c7d781530d3a05cc7c6801100a2285c15082bd07163ba44d68309108241fc882826506620e3c1ca830f02de3f1c1d284f3000e073cb164173829e055c7d741539cfa053c7d786330b72406c0b682ad02a618e4223814f1f5e358c7c68051001e02a47a593a507164eec1d180eb1de643220a9c6330b72053c7d78d6302a505b60a793e11f5d054e73e8fe302a618e2014cf8d1cfa02a47a587c5108241fc80d814f1f5e40240148dc7054253ca0a9c0a91e96003c80e87c5108e201c420907f006a111c22a808f201226f438b414fa03602a414c8f4a82430c8c0c0411d88b210e208ac4cb202904160808d70815309ac04890d9225202a412d82cd07ee0f0c1fa95e9267e17c436b88b7011e27fc24f850d02d902a612d80f901fe03f473e90d9203209ac7f19129203a01dc08e8ee903fa405408a88b70066175c07b894120120c1c0238249062e3f1c08281531f1a01a486b83ab04ee019c05486f0823b0ca43d2408981123d0a072c30305ee3b72062c2dd018903660508b18817f13641004085813e34f2035c05900d501c633680cd08550156190839680630284af4400f899600c422a800f00aa134c24c81a7121500c604285e90e82200cb01800f2b8e18e4018832519c500c62ff86010b1e4e92007c07100321d0400785c30b9207d4234400f8996135c038801900aa1d042f486c900621bf406c84470a16140c2a0832b064a003c2e8845306fe17fc30282f5090e047416683f70b261d440c182e6801f17a43a080310dfa0c9406c85030a1613dc22a84d300aa1264265808500e200642e083ed2c1a192c21480110d3e16442b480bf068e14e499f90f1057a05cc6bf8a330b6a03940478481001d0396067834481b302143a085e9064a200a018c4d300aa1be412e87730932028426b808500e2006424387410bd20484223845509ee142c07280d90c0a45442b48b3d0696174434589c1068e14e4198863d267e00c487882bd173a0f2c76f8399029e3f047a18a211fd2041416a914f2605053e0408f388243021402a87410bd218e44ce880307e607fc16140e589a6015424c80a1010a01c43a085e908aa142c06c860121d2) (q (ReplayFast.packedGroup 6 0x20c000844701fa064c38884092a32189c38e8d7b01ba56b4198926d0846122445281630d0602841b1802f01860114a6386e9103a3404181884510ee0dcc1f48da91ac1020e04191290132020c07e84d70996134c01489af091e04aa04cc08301fa44a4a6380771652111c07e95ad0002135c40e8179199a16c47404083888e064c6bd80fd2b5a01dc041851724da10ec125887b00ee00048eb82bb1c7231cc4198229146605b40d74083888e064c11d80830f521ec438c84bd239a541c09e4083832610242238d7b01ba03f407a95ad0002009c0b68083000a26bc2d1885f031e03144344083811e03f403b800116522d3c71c836d05c207bc0228082812b13e4031407980f203f4014806100ee3a6c0598e71012a0d7433080a8812b03f404c8e4505763a6c01480610cc202a48598094813303f40598e711d3600a403086611f020bd404c40b387e601e407e802900ee0e3417a832126ea391203cc0fd00f200a403080a90cc23a6a054c2f51f023914190832b06520c5c7388e9d0d5a38b204cc2511f02023417b83e11cc501e607e80991d36025403c83e105860ab400081f300ee12847388181072e09ac6d787110e6501e600081f305860a8403c806100ee19e433988a7016e496c5ac964717350266000823907ee0fcc74d8099138a07bc04a88a7002a055c1a84099857602541f983f70472005485980f109ae160a04ac25b011902467238d2c811b335c74d40879ffa56b41498fbc810303ac218406ba1ae34f2030c001004d00ce03b8d3d01320e5c0868275061e0804198803311f1017e059862e8077072c9bc402183ba11da00ac3a306350046253800780420244008800720a63d9c09084151a861a84af1803b086a41540148f05002a0c3c0af8fd6802b055c00a403b82ae0c9400ac3e10e95004608e80070242285c0078091000200e40088099040200544898605055e00a40a28539267e030413c8d39090e0cc485b8033912644144748fa31fb20a647994015805207640038a1700221a74669801502420244100800f01320fcc34f8001007600cc18786650b5e0d04409859101520f343c583e50d4900ee048844704fe479a019c03311f10046003800f041e0042019c091000e0484a418039113a212401682571ed6391475c80951e6500b67b4847d20ad004604f87030d3a001c35e8295153a0e4c007809100020fcc090869f041203dca418157032e0e5c24683bd0a2e4cfc060813d090e15c401480910d1626940fe8f6928c2017c75c4007805a001c0358010805b05bc0038091004200040169053082a3d9c7fc8d6f0bc23c141818011013e006401f8059042a00bc0df8126805b0984003c0910002001c016800f0c0a055c2b49637006634f2016c0910042055c20a40078e42024401080010d16055c20a8d3d001e1a7434f8605005a0264087933f0182107413c9221090e00e410082bd0afe1dcc003802901a63e042d980811ed100ce29c933f04f2488428682bd00c200cc003857e8067142c09a4021805200cc01082990c22021c33e85991b320a8c15e87f1000200ec223808d277a53b4af582ab145a00440cb839509e2295a01dc611010e034404f82ab055202fc019803d004219f42cc8d99057a1a2c29c803b0cc602ea01dc03b0c22021c6cc82a3057a00cc00080190d164b8c5ab889d1d8621243928f850e1e02e44cc40d1817e06fc0108033053200ec30880870546024415e868b040207942de848f25c62d5c44e8f7b10920abc39285391a7a0d0c1c7839505ea05bc3e040bf80661844043867d0b320af400080c1090e4b8c44e884907aa0bd46a340bb82fa314429b8c12811b00fc22395a70359021e0468087006600840488001053202ec060848701a23ecc05f80910f2600cc01485b1134a05dc69e40d1800202440108033010e02ec06084870be24cfc14c802900321a2c2a1849911ae396412189851ef6475c7d840bb805207840f282010b7a123c4aa889d10921c9450b8d3c811b023404380bb005200cc01e80210d160a647dc8fb3091e1de40be40bb89aa023404380330122080404c877b005102360438611035a111c09480330042184418840878c22054a019c09100663ae401dc001083900ce01980210c220244082868b0076021c014808d090e125cb228f5f112e190447e86310ee602ec7228175022e3dac35080950fd63ccc18794a281770614108408d8002514c01d40878052021c01f8091007600cc08280010d1602342439645112a23dc0808721042251a404dc09b030d02360009452810f00a40488f3d00760004043848728a5021e0488e45006604140bc803b0842002c3fc84d31ed500ee08f803300420244082868b005200ec2398419113a225440488f701763d8c08380871e7a04040c48e4502f21b140be80d1011a0bd43b98d4d2965062634586110122041401980290076106444a88f7020256540c4805d057a1fac17641898c2202440198029007e021c05d8f63020a1fc40008d090fba1f8c79e818902de460c0469069037e0b020c4cb9d125e2e542df40878c22024405d8f6300663d940148105004211cc0439595000205d4722818508e2062424c81bf27f6023429a816f07cd05d630880912b2a1a2c1218f1b022e1a842cc95e30fd60b0c154832502ea502208bc67d142d0406b028f1a8177) (ReplayFast.packedGroup 6 0x3ac03c8179290e02bc05a80f901263b0a034c05b090e03f401782bb001200ac014801101d6111c03c814f00d205e4aaf94870096195c761405b805e00240158011000201a437683c500d619e2017c02b0022018402d80bb015201dc60a802f1e4d02ee284805b0056004403080771c7202a6330806880b7016c015801100ee02d40548c97125e02bc24885be8153142402d802b002202a405d800f0e62566a05dc05b002200ac05487db001201dc0ac80bb0afa1d9205dc7db0b8a421419780bb0e6a1e440c140bb92e61272054d25b00ee000464b8639026a145c37c819309d2053202dc02b0022000403486ed058602dc008802b00d2018403b80010cbe02bc05a80bd04da304c02d836901f614ac5ed400980560044000800910e602a4439802b002201a486c801100ee02ec00484930cc2018205dc09910e600240158011000202a63768068810b02441b383a0801302a40428487005600a400880eb03b202ec0bc89191126214c43980692876521c00480531d863bd428d91d71d9a0a8415d8643016e58b414340bb810a01e2054d0d9013209240088077225218d418b80a900ee1ea43ed8133125d02a603b8011013244a431a83bf210a21cc16180db02b209242e280ff016a435c2dc93a505721ed406b814c81330f1412d4085810a43642438773005600a400880fd10e644a440e864d02f204542564085802200a422390d90326121c04280bb015251f405b80dd0132050a054c0bb002200a422390d903260214a3e806100ee08e415d86cd23ae096c89480af017e02a4221801f018a0e1c3fa81bc818b01dc79840a9ac2202a205dc447002200a486c8193010a02dc243806100ee35ec21e8441002603149ad80bf015304e432f8354813303f406840858b6e435a015c0290022021404c80bb00560fa40698487016e02a406240d3888e00a407e8001083652c43c380be818b03f424a83d5062e0312068c317092a031619580c388c220744d1864c817f03f40e7402b81760264042802901fa000405f841b29623a6c227802b06a6414a05fc0b7017e24ac05d806100ee031406140c98d2e2c2a062cb370d2e2c22061c077166102fe03b8b248177021403b80bb04b60f1459240bba3e602ec008807725420fa4042824905c62a3c51988a70e222d1205dc077002205641f492a1106601843eb808504a22ca433091ea813300a40ec8098815343640424099805203ac03c862b00fd021600880770152021459b8099078a2c7c085806b80d626d204cc0771612018459280990fae496c2b08b2906762cba042c08500ee02a45848029002201843e4865f0d2e2cc405d8b25043647fc91b823123d6221c3cf8557122a0d9428740bb8052004407e80eb2626135478390531d363da422787c2815303f4042807700c2004415f8b370cbe00a407580b71652414c74d8f69000a113c3e1904f03c63c1a042c029002203f403b80eb001e25ec07c80490152021474d8f6920ae053c11280412066012c301845502ca110a054c6110152018403b8b09164a026410d81b70167198432f8b2924b62cda054c00f00920aec0308077163a2c7c1e28b37236e0edc5914099964a47cc598409384024f849a885c104f5021603b82bf016e106a035c0e90b0501a607e8110809301dc17a87a51549004607e8e7100c203ac02484471ff6004479e86611a7a055c7c28283005100460248ffb00d23fe42ea844701fa39c40758011005251147c2404981fa39c4030800101d63fec32f865b010a004403580291f0a1a047fc800f0c72012412e8ffd0e3a3b7c17a8f7c810b000469e80851a823cbc0498ff907f218e2049cd3d1ff6055c7c280610cb603f4738808781d61a04014406b81fa0004ad68787295d01a607e8e71005211547f580531ff6111c03080eb010d004600890d900d1004601480fd1ce2018400080eb1aaa56b4035801120de3fac0298ffb010f1984aaf406b81fa00046aa95ad00c20b0c8eb809308b60f146cf8ffa802300440008d551ff20aec158806b008e096c2df80af01b23332035c0011aaa03f422d804704b6019c5a240118002355428d87a90f62004438c8099010e17b403540998002355407e82c323ae024c176845b078600740e380c2810f00046aa8011069e1c6430685690f5203f412582bb04de021c38d80470e5e076c8a682d6810f01dc28b81c7239a011c0ef40118c1a1ec43d4806901fa41bc139875b293a116c15d8013002247342b881de80d300a438e80690e221cc450480fd10e60c5c0438ede80d30264307806920de09dc8eb80e10ad2426c07f80472bb2032452e409981d61c7407e8e71005200dc7fc85d908063faa041c6530c6d011602281d11056149a017c001088e00bc31c80ff01f203f427c802f0e22546486c8447010601140e8891d0db61eec8f3408381fa020c27c802f0e22546400784470e3a026426d88a32a962cfc81a80a90ee600a4a5784ad05e502a6017800f01061c44a8c809909b6228c28280a881331d2404184f9005e1c44a8c85050e8e111c0008203098e253c04c842302ce2194054cb6f0002009c61586971861026600790d900ee181404c872f0ffa01941a482bb065e173204cc1b10416552c31f40838132111c03080fd09f22c6c041409980c200bc07e84230a62020e33094b0805f111c0c980831402)))) (q (q (ReplayFast.packedGroup 6 0x2bfa022c00915cd010e0048af28033002400c4041a74a1924071403d82e6312c2fa8c44806f28840728088806700cc68d4035a4da108c28b40338086420c0038507282603f435f8d21004e0f1401986b900da06b460e8acb02b601c40639031052e3e6a019c19501fa010c4c5808b2826066435c800726b6097c24f85b9153a0ada000c00100321fda017c17f1f963f0c2268e5e805700245658b6d244a307200dc009059900462848a00801b13ac11f400980120fcc00680fd00363914844801100121d3400d82c3054200340158f1b005e03f4a63402b801a03f400d8e4500221c7400480eb00663d9c08284031eae41bc1be802a806700443a68008805f003407e8e4500221c7400480eb00a201ec400907f278a09a41328f670b5a0cc400784a91ed600a417a862c803709ac0044011801200441f9801a802300241f9802900ee00440478061001200347b48661180a197c609925b181a0d6c07e82c3016e20cc21f82a11c8a03acaaf85a700963c6c1548a0702ba00ca008c00906b6513c008401b801201dc02a401187d2002403b80550022003403080771ed202cc598401184420fa4006800906b6018403b8055011e0e541cb82531ed20cc417a86610cbe1954446801113e227b4192810d061e3dac75c8f33194a23a42b3837880230024006807707d201547b480610cbe198400080110c723d9c168925b199900461f482c301fa0a84004800d00ee01547b480610cc239141ca83d901d6111c014955f0b4e01340278f1b03f20d0c0ce872e801b0044223800d05ea018400d86611f0200a2008c037005e0aec00d800906b6018403b86610cbe00446028c13016e496c5b58833181a1f5497f843f0816302a008c009005e004400682f500361784030865f0cc20aec1ad807701d60f64933888d006a010459b8b29009a013c1df83c924b62c8c584883303e900d600d800906b60184933888d11ce004401a800d05ea178412b82990cbe198442388db006e08843b6803d034e138c0dd403d910a21e44468831077e0f2401e9235008a2dd42b08b76808b15648ec403d97f6496c5fb4037802200bc15d800d05ea006c2f0800906b6018403b800101d6300c59384a307b208841298da1009a013c44683c903f20efc133401180f203f40088e9904a20024030816d011a350c3818738805f285c004400d801a00ae07c824b001201dc1f98a170f2e017c84882b107aa293c1e5400d805e0944004807701f203fc006802b29060fcc3cb824f067e017c1e5402b8036018433089a500510036008800d1f3603f40088e9900a200bc36482510072006c2f0800906b6018403b80eb01f203fc01582572b46210483f83f30e8a4d4c5ec833108d60992015c251007a07da006c01101fa00bc004806100ee03e407f800d00f238b430d83f30e8a4d4c5ec82fd08c21aec270400d84a203f4004801b01fe03e4030868f0d1a1b2401780390bc209041ad80eb005635cc761822d006e011412b84a31082211c424800d220a201c03f874509962f647cc861301060b7c0248f7f0d6604249b5883f073226dc7bd4049800203a42f984f71911011617e8f7f007b1aec2708102806f00bc761801b01d63d2414c82fd1ef60f847bf402b80361784043401b802200ac7ce801b006d00ae004802b05ea00bc783830920ae0bf47ec86bb29561824089872e806f00ac17a802f1e0e0bf47ec830920ae004482980fd1d3600d4075809101f20cc407f8102805f0604004402b8022414c07e8e9b05b200a200dc0bf0051004603080110cc200a400480fd001e1794128800120ae006c0df81e11e0e0c2471a8447010223541d68fd8803700241f980090022094403b82c305420014827801b1a6603f474d8f9d00a2003c198826520fe210426a802c8037002400880ff090e552c5a4800f20ae00a401e835b00ca0eb435b86d71fb20cc4022959d1e0d00460148011001203fc07c800f0bca01dc07580791f0250eca4382f5009606047e98819142e1e5c19e833f06820d8c17740118012000440240098052006c01e802f0022018426a84cd09ae00240029051208e0c140f693408013006c00480290092269200dc009005600a400880fd01d6391401b8053298e3d9c00d80851e35006e01784cd01fa016c8eb82bb005e078400480531ece531c37480291c8a00dc0088f630372135c44c8f6b1202006c35390630ee6085a02dc00900a63d9c01480fd1c8a03ac2068f5680a7002407e8e45005203ac0078f6b0bc6014c02d922123ae012ca30938a80b700bc266800901fa391478d80510052003c7b585e3005e004400080eb1ec64e2c2239461040618e4298871d0846066c18c8f3280a700240078f6b005e00a400880010542016c78d806908aa14c431c84cd0e3a1d1c39a84231ec6014c0cd82ad01aa3cca034c00901fa39140288029006e03aca3093e51ead016e15480538052002407e800f1ed6178c7228037005e000407584d5099a3d947b18005063e224c45e80532876111ca3080950c71014e0078f6b0d4e002c02984bb1eae137422a8062805f016c01782bb005600440308069012601e45dc806b02f634c49518c1c8127016c24380fd001200a40088093103a3ae400789b51349024e004802b0052004407e81790b623912035c0290bbe016c243802f057608e4004802b0022) (ReplayFast.packedGroup 6 0x6fc0008697008a022c1e9859f0a860ba42a48c8f240a480c643845d08e90116035804500e201cc030846d0ad61262039c01b077601c4048800100be06fc5ea80d9051d01c6090804517aa017c000859f0aa601ac9068bcc808b01ac00d83bb17aa00043ea805f008a167c2a48bd2808b0244022819f0eba264c49888df08ba21e4930909b00f501ae0408bd500d623940b49295179d01ae5ea95bb00032f5402f81bf00d6000409a9225252a04a44068169105a23940b08bd5043a253ca788bd88003017c5ea8071072202940d0883500e60002038c05f00d6006c5ea80f3244a243c094819f077604f2000c12900022f6202fc01b17aa01c402f806b02860f1c1dc8129027a1d5c1ce80f302424834090805f00d62f5400d8143078e04a41dc813d00e202942a381a90d22237c46881cc80bf017c00d8b65078e2f6a02fc08500e22f543b9865f25ea017c8fe8543010e2e141e9920505d1021e5ea80850cbe4bd4038801b07ea0ee4043812117a6039c0d884d1028d021e00d83b917aa017c8fe85510a86021432f92f500e20fd40438089236e316c62e920f08da06c43d9853b036a02e405880e3015212ba044c7d518d631b459c8c59241e11b406687b3036a02e436180db18d1021e00d83b917aa017c8fe8551010a197c97a80710d0e039c0438c6b20da31b2043c08500be021c223875700362f548fe85510cbe0fcca669597025a2384472866910aa05a4484921501de0a7c20f8f810e463fa2043cbd501fe14cca66405f810a2f5432f92f500e2006c02f804507720414048807b0eae1a1c073922720da0182042cbd5044e0202038c01b07e62f54095806b00e2017c3ea866b078e0ee40458091274e0f6c3ab890d120612e447388790dfe53340f38223262a021404382cf247e1c24044412b96ca2f3c013801b078e04ac0b18bd4825719ac48693a70255058e3ea95c2810f021427d808682c3050c94980a482b701647384105a36e0242074d3c500a228ea019c0590065031e8ac922f01d2453205ec5732626006a036cebd060e3dc202cc0290b8e0b14243845900da111c0ec850b0a12140c209808f1132240402c84d50afa134c264810502b6150c01381a70cbe058402d4059818e0b1424c8059017905868a0802682bf125c989415b9ff6415c8258a35060e4f2a010c0fb03aa077467184f70042116c39590de8043142c010415986da4202078c0d11a1e03c2099c5dd1ed104ae0ac8128824f197c095865f0266068c0934159811632444568c8682a71424003407d9232227440481250386070487f857900f903d607a8007800e3682013c007004d03ee00380fa81d7001c07540e5800e03920a8c00702b5053e00386ec829b001c36a414b800e080a0a2c0070c71050e0038b88827b001c6374135800e3212099c00716b501ae003806a8257001c58b4129800e324a093c00716a903de0038cf481e7001c63f40cb800e3392052c0071919027606580f28137158ca0c809d0135025e4d2902681273a0472583eb1349015e0a5906e805b197c9898ffb0a861e6c18384d51e0d0046003802d01ee00a402b873d00224ef404a83c7024d004600883c70129004600380931af6426c343802d012e1c443f3874f0d0a189c2c280110de60bc40524127903e3c1c7fd8e9b02f22c9a04bc127000e025c0ad8117800e05b40134097800e00b4376905280af049c0038093005a346c286805709f6045a02bc1ad012a0f1c40f815b20a500b600380f7001e049c04980970c721cf438881d307ea00b418a863f055e2a943a4800100ae0cbc07f88751d35015e3f383e3006b0f0c04a402d824e024c31c871103a603dc04b873d0542080c007833124da00d452d8b3f02c60c4ca7086ed005a3e7481980571081049e5288094822f2c6c6bd80630556426c28b83af076e44b2000c0010a12001c5ea808101f22d941138115022e23940b480ef0a1a03fa08bc6eb0fb653342cd8c8d0a8642fa000c117078a0b0c33e80010b3102963d980a48243001c049411f8f72163207ec16f01f9029632580a480cf019c8eb40198282006200dc00700350476b3e8382822f0f1400d411583421524372411187ee0e9a087c3f702150436183881c82170ac41f14107820e00a2084c4eb0359030e06195ac820f2694a3040839876020c61e8c430a8e47f2015c02b1845041678284011dbd040e7c38fe5263a39ca080c48b134902be00380ae80130024a284031801200c207fc0090ffd03f600481f081f7002419340f9801207a207bc0091b0903d6004815081e3002429140eb80121e12072c0090f1d006600c816081c7006426f40e18012107206ec0091235036e00c843681b3002444040d7801217c206ac0090549034e00c886681a3002499f40c7801244ea062c009148503060048170817f002450640bd8032235a05dc019119502de00486a4816b0024a3440b38012514a057c009277502a600c8520812b0024060409380120b1a048c00915bd022e0048aec8113002456e408780122b92042c009155d020e0048ace81030024563407f80122ada03dc00915b501e60048af080ef0024565407180122b8a035c00915d501a60048ad280cb0024556406180122b8202fc0091571016e0048ad880ab002455d405380122b12027c009158101360048abe8097002457740498012)) (q (ReplayFast.packedGroup 6 0x3d200fc01d0026001c018871d028a007c0158439004500ae0c6806c80470074009871d028a006400380010786009c0188095090e057c049909b0046197c04b8f6e8047009c05e8c3900b656c403a8507109d007e00e8013000e00c438e81450a0240047a08edf200600f4896830902023f9a00ec01910e644a40198013000e1c740a2800b2b5a06b400e8001076e0c5c665814709ea2e9200cc013000e00c438e8145003210548298ff9006644a443980270cc200a400e8023018500661fa83f700261c7400c851700261c740a28007003e04fc0848148803f13b40d640198556004c38e801f00230fd41fb80e1007a027c8a2873d0c32087a003c01b001600646698007078a0f0c0384007803602bc00c802b004e002c6698c170cd6004c38e81450002336c5f08011006a001c6119053005a054201ac00b0afa031a015cffb1a7a0264003401980360fd41fb80af00261c7400582ab003230740158015006e3ef4009871d028a02bc7fc80271ff61a3432a86130c2e36fc0058f8500ee089c4eb89db0f9e0a8400f95bb11be23940b48e71006a014419a86b1097100ae1e283c3005500de66d83af17c1006605780130e3a0514150800b017a001c00c801f20a63a6c0998f9d1ff603a40bc8a35004a0cb47834035a78a02747ee40318e3a045a010c3012789007e05185c70066004c38e81b3003e0a5468d8141045603ec00d83f70786000400a93790159007e0d983b90035004e00d80e10872004c007801f011e1bac3f380310016048439880350292071415680a70156037c0e586b509961dc4269853a803f44a4009c01321b2023c00f83c307ea0bd400983f3001600fc010962b24da346c3dd8031012a121c083402187e6008400f83b700260fd4022820d006d011604783f3003e00fc01083c3076e0fd43f3812f02420acc06b86f6807f0fcc010808f003e0edc1fa8013001608141038423006f052c40b401f802609741f98aa50001004e1fa83f3011e1f9c01889ff02721d3c41e870b002600840f585d303590076086864c802700cc04783f30fce1d3c3868139093e00c40908013076e122400e801f270a002c2dc82590245004e01980012106004c2218057027500be514813b05f200ba01ac415045a0232018c1bb011e00c407c8c230242001c0138077183a089c8fe855125ea5a543638c148063023c00d802b0dd60f141f980310c2a45342be80948063006c01583f3078a1bac00080e11549008e18b80008033001c12880270016048403b8019183a56ec11388e12d2a215460b8cd304fa0a6a00cc0770036009c61187c9000e1414894808f003201c45b689531836017c0fd8c148033141428383c30002336ca24400b8032006c01e83f3056a002c04a80171a79002e018800b004500c600c801b0242055c070803d05620abc05783f707ea008408f818f0f5a042c37b8349099e1b5c01883b3037900c629780b480430cbc05680008033002c01990d704d64364894801b024216dc15882af003208bc11e823507fa03442168279004221442f384f703fe259a010c01b003208bc04a800b0931006601990d70b6e048400d912904b64364023800b003202cc01081d7017d008615782b1025e0724224806702d620f422d839a8033126401a400b80320084050800b00ba506401f8721024208ac06980bb055e04ba005c937006200dc005822d008900de49b808c801724dc0058031815e34f2005c037004200e424b8487126e00c43748045040216f40148179084216c40058d590d8a01f40374045806224dc20a403182420abc158801b004200dc00783f507ee00c400bc35b0786005a018c605007a125c05080d109b62d0401892df076900de05080c0804300dc09082b1003600841f983f70d6a02dc04a803d078603ec2fd814f008900de035801b004224dc3a286eb001e578405b809501c200f42fd83c30002005c01b8e7119aa3344227815280d70ffc0104031823213f4097834f089100960d28000804302bc00d80950786018200cc03100360f0c12d401780c208bc01e806b0bf64d543d68113002e108c1578120802f01841e38ce300d608bc01e85fb0f5a02dc012801726aa003c1099499004212942608439003101ae000825b01c211e2030c25b03ca0004070803d0e7e02b202bc131145100f6070803d076e096a01ec3b907760edc06b80d1000202bc04d8061001e00f402b812100d601cc96f807180e22db2039c1910746062a038c027182e308c92f807680d70fdc1fa83b7000201ac669800d27d604442c1406b875212f41c2405782420edc1dd800100d600dc003818b00ae41ba035c3b7021d015e1db8b1b021e42c201ec3b9013601840578095090e0eec02b8edf00d6140c01e406b8996478c24b81aa807b003c01e84d31dda3c2c717899b1d8a055c305405787720edc1dd850b015e025402b8121241a426c24b9313007a3fdc284807080af0ee404d8061076e0eec00780af012a121c06880d700d60484087805708b501c601e808f00e20002035c50b088e1b24000850909a6132c28184f7011e06ac01e806b00e30c0c5c9836d024e3db2035c0271ffe040c041898f034d01861db8001015e2a9202fc7c90aae046c486893323f10116000912309ae00da000c01b00024c4c2ba801b00024c4c2ae8001017a03aa000cbd500be) (q (ReplayFast.packedGroup 4 0x2c630800b029a598408a800d0722319a007c00516f9003664e8c630092445c06540038e0a19b41ef80030972233448194d126321a4a003c503001e001c28480f6800f003c0038503024213dc0478069187a0314006851518a22cc40aa83bb00162fec61983db033e1892007c00f0a06142c598400f8e3a001c28184f7000a03f400780270f9e30f4628870502aa1f841e28001024a009485191c70d9206843c08c44801f009c006c65f024201a402f8d5312c230ac622920d1865001e2818b77000b03ec0df80e1007a048400380110016111c02c8039078602bc00b81e500c2003c013801519aa04dc2808005141e003444c865f11b2156c61c88ad00b50056156809f0e0600ec14a4013800e0482005c00b2a7900460238013000e4364019845b09ee0042009c013002e006a009c00705424364135815b001600a47fd8f8500423fe2008c00b01e10036003815b088e0a840058fe91f1240042ec8d1f0831001e00d83f3000e0c2c00c4007803a006405e83f507ee004c38e801f001a4de467185071a360004009871d028a001c27a8011002a2a743c6802e8023001c0318190801b007400c8013000e1c740a283b7078610e404a80d102be426c006840503210036009871d028a001c1fb8019017a009c15580410022003480684f50cbe) (ReplayFast.packedGroup 3 0x1b002600f400080030fc200143c080e101ae002426d89f326e603b2000c0030a16001c37586f900021b2401387d5000a0484005815d011e1bfc06e88e3123e056403288ad1655000e013800d000e00142cb865f0006491c072800d000e000cadd88e51212485430888e31192491c94285090a1613dc0028059001603245c08b7f27625342001c007000a142c06a800d0cbe5a54284814d09ee0164032800f0016004402a8053009e01fc3ab80028023197c355863b25ea012c1c88042801f01e4355804c801b016c0038509004e003cadd928511be047442c80cf1872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33893 : (runProg 6 (evenMask 217) (s33893,get4 s33893 0) p33893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h40 h70 h84 h86 h88 h94 h98 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z7685 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4316,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5257 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3596,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u22 Z1026 22),Z4628,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1920,Z5558,Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R Z6845 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1298,Z4893,Z1298,Z1298⟩,⟨(R u108 Z2278 108),Z5918,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3019 63),(R Z7150 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z594,Z4068,Z594,Z594⟩,⟨Z1427,Z5100,Z1427,Z1427⟩,⟨(R u106 Z2393 106),Z6292,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3201 u30 30),(R Z7330 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,(R (R Z7757 u98 98) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4392,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1771,(R (R Z5275 u20 20) u84 84),Z1771,Z1771⟩,⟨(R Z2672 u20 20),(R Z6712 u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3644,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1129,Z4716,Z1129,Z1129⟩,⟨(R Z2002 u40 40),Z5713,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6872 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,⟨(R u94 Z1325 94),(R (R Z4924 u20 20) u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2313,Z6028,Z2313,Z2313⟩,⟨Z3082,Z7187,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4124 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u30 30),Z5156,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6420,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R Z7397 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R (R Z7802 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4472,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R (R Z5301 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6755,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3701,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R u88 Z1228 88),Z4762,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2113 106),Z5757,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),Z7055,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3886,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1371,Z4978,Z1371,Z1371⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨(R u108 Z3111 108),Z7235,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z678,(R (R Z4196 u20 20) u84 84),Z678,Z678⟩,⟨(R u94 Z1536 94),(R (R Z5219 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2530 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R Z7576 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z915 u86 86),Z4552,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1874,Z5453,Z1874,Z1874⟩,⟨(R u22 Z2769 22),Z6809,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1264,Z4817,Z1264,Z1264⟩,⟨(R Z2210 u44 44),Z5811,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2995,Z7115,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z545 79),Z4000,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1398,Z5055,Z1398,Z1398⟩,⟨Z2377,Z6212,Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z7268,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R (R Z4220 u20 20) u84 84),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5237 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),(R Z7644 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R (R (R Z7734 u40 40) u98 98) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4332,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5262 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z189,Z3616,Z189,Z189⟩,⟨Z1063,Z4644,Z1063,Z1063⟩,⟨Z1929,Z5576,Z1929,Z1929⟩,⟨Z2855,(R (R Z6849 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R (R Z4904 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5964,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3037 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4084,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1436,Z5112,Z1436,Z1436⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3210 94),(R Z7341 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R Z7767 u98 98),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4412,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1782,(R (R Z5280 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2684,(R Z6738 u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3654,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4732,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2025 u104 104),Z5727,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6883 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3866,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u94 Z1331 94),(R (R Z4928 u20 20) u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2319,Z6110,Z2319,Z2319⟩,⟨(R Z3095 u44 44),(R (R Z7195 u40 40) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4144,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1481 94),Z5182,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2511 49),Z6426,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R (R Z7820 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4500,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,(R (R Z5305 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2739 113),Z6760,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4773 u20 20) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5762,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2965,Z7067,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z503 106),Z3934,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1381,Z5010,Z1381,Z1381⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3115,(R Z7249 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4200 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1545 94),(R (R Z5224 u20 20) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2534 113),Z6472,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z7593 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z940 u20 20),Z4572,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5522,Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R Z6816 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨Z1274,Z4822,Z1274,Z1274⟩,⟨(R u108 Z2217 108),Z5827,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,(R (R (R Z7130 u40 40) u98 98) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4016,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1406,(R (R Z5061 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u106 Z2381 106),Z6244,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4234 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,(R (R Z5242 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6572,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),(R (R Z7650 u98 98) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R (R (R Z7741 u40 40) u98 98) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4352,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1725,(R (R Z5266 u20 20) u84 84),Z1725,Z1725⟩,⟨Z2647,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R Z193 u84 84),Z3620,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1071 u86 86),Z4684,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1945 u40 40),Z5583,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z6856 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z4910,Z1316,Z1316⟩,⟨(R u108 Z2286 108),(R Z5990 u98 98),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3051 127),Z7171,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4098,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1443,Z5142,Z1443,Z1443⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6324 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3219 94),(R (R Z7360 u98 98) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z7779 u40 40) u104 104),Z35⟩,⟨(R u79 Z788 79),Z4436,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1789,(R (R Z5284 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2694,Z6745,Z2694,Z2694⟩⟩,⟨⟨(R u70 Z282 70),Z3680,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u88 Z1162 88),Z4740,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z7041,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3875,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1341,(R (R Z4933 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2338,Z6124,Z2338,Z2338⟩,⟨(R u108 Z3100 108),Z7218,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4160,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z5192,Z1491,Z1491⟩,⟨(R u49 Z2517 49),(R Z6444 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R (R Z7829 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z864,Z4518,Z864,Z864⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5309 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2750 u118 118),Z6767,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3733,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1236,(R (R Z4779 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z5782,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2986 u42 42),Z7081,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),Z3954,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1388,Z5028,Z1388,Z1388⟩,⟨Z2362,Z6188,Z2362,Z2362⟩,⟨Z3124,(R Z7254 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4208 u20 20) u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5229 u20 20) u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2540 113),(R Z6536 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z7602,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z154,Z3578,Z154,Z154⟩,⟨Z961,Z4588,Z961,Z961⟩,⟨Z1901,Z5533,Z1901,Z1901⟩,⟨(R u63 Z2821 63),(R (R Z6822 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3773,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1286,Z4841,Z1286,Z1286⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3006,(R (R Z7135 u98 98) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z567,Z4036,Z567,Z567⟩,⟨(R Z1415 u20 20),(R (R Z5065 u20 20) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u106 Z2385 106),Z6264,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3175,Z7291,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4239 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5246 u20 20) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,Z6588,Z2594,Z2594⟩,⟨Z3318,(R (R Z7660 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R (R Z7751 u40 40) u98 98) u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4368,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u42 42),(R (R Z5271 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R Z6668 u118 118),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1083 22),Z4700,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5663,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6866 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1320 94),Z4919,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2295,(R (R Z6003 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R Z7178 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4112,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R (R Z2475 u40 40) u44 44),Z6404,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R (R Z7377 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7795,(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z4456,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R (R Z5291 u20 20) u84 84),Z1808,Z1808⟩,⟨(R Z2698 u84 84),Z6749,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u70 Z291 70),Z3686,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1181,Z4754,Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z5749,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3881,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1364,Z4967,Z1364,Z1364⟩,⟨Z2342,(R (R Z6142 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u108 Z3107 108),(R Z7228 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4180,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1529 94),(R (R Z5212 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2526 113),(R Z6456 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R Z7838 u118 118),(R u65 Z115 65)⟩,⟨Z910,Z4536,Z910,Z910⟩,⟨(R u108 Z1864 108),Z5419,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u22 Z2762 22),(R (R Z6786 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,(R (R Z4783 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u106 Z2181 106),Z5788,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2990 u42 42),(R (R Z7100 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3982 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5050,Z1393,Z1393⟩,⟨(R Z2369 u42 42),(R (R Z6205 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3136 63),Z7261,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4214 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5233 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z163,Z3589,Z163,Z163⟩,⟨(R Z967 u84 84),Z4608,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1912,Z5551,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6828,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3797,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1291,Z4858,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5871,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3010 106),Z7142,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,⟨Z1421,(R (R Z5070 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2389,(R (R Z6268 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3194,(R Z7297 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4246 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R (R Z5253 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R (R Z7670 u40 40) u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7686,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4320,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5258 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨(R u22 Z1027 22),Z4632,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1922,Z5562,Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R (R Z6846 u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3826,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1302,Z4896,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5926 u40 40) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3023 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4072,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1430,Z5106,Z1430,Z1430⟩,⟨Z2398,Z6298,Z2398,Z2398⟩,⟨(R Z3202 u30 30),Z7331,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7764 u98 98) u118 118),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4400,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1772,(R (R Z5276 u20 20) u84 84),Z1772,Z1772⟩,⟨(R Z2673 u20 20),Z6731,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z4720,Z1148,Z1148⟩,⟨Z2015,Z5714,Z2015,Z2015⟩,⟨Z2912,Z6880,Z2912,Z2912⟩⟩,⟨⟨Z470,Z3862,Z470,Z470⟩,⟨(R u94 Z1326 94),(R (R Z4925 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2315,Z6104,Z2315,Z2315⟩,⟨Z3086,Z7189,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),Z4132,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1478 94),Z5160,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u108 Z2492 108),(R (R Z6422 u40 40) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3243 63),(R (R Z7416 u40 40) u104 104),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z7813 u118 118),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4480,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R (R Z5302 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6756,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3703,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4764,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),Z5758,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z499,Z3902,Z499,Z499⟩,⟨Z1375,Z5002,Z1375,Z1375⟩,⟨Z2348,(R Z6162 u118 118),Z2348,Z2348⟩,⟨Z3112,(R Z7236 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z684,(R (R Z4197 u20 20) u84 84),Z684,Z684⟩,⟨(R u94 Z1538 94),(R (R Z5220 u20 20) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2531 113),(R (R Z6467 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z7588 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,Z4556,Z917,Z917⟩,⟨Z1879,Z5480,Z1879,Z1879⟩,⟨(R u22 Z2773 22),(R (R Z6811 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1267,Z4818,Z1267,Z1267⟩,⟨(R Z2211 u44 44),Z5813,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z2997 106),(R Z7116 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4004,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5058 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2378,(R Z6228 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3153 127),(R (R Z7272 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4222 u20 20) u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5238 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7645 u40 40) u98 98) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3392,(R Z7735 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4336,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5263 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3617,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1064,Z4648,Z1064,Z1064⟩,⟨Z1930,Z5577,Z1930,Z1930⟩,⟨Z2859,Z6850,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1311 u30 30),Z4906,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5968,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3045 127),Z7167,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z603,Z4086,Z603,Z603⟩,⟨Z1439,Z5114,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6312 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3213 94),(R Z7354 u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R (R Z7768 u98 98) u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4420,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1786,(R (R Z5281 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2685,Z6739,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4733,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),Z5728,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2926 49),Z7037,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3868,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1332 94),(R (R Z4929 u20 20) u84 84),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z7201,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4148,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1482 94),Z5185,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2514 49),Z6428,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z7430,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R (R (R Z7821 u40 40) u104 104) u118 118),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4508,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,(R (R Z5306 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6761,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3721,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4774 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5766,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2966,Z7069,Z2966,Z2966⟩⟩,⟨⟨(R u106 Z504 106),Z3938,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1382,Z5011,Z1382,Z1382⟩,⟨Z2356,Z6172,Z2356,Z2356⟩,⟨(R u108 Z3116 108),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R (R Z4202 u20 20) u84 84),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5225 u20 20) u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2535 113),Z6478,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z7594 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3566,Z139,Z139⟩,⟨(R Z941 u20 20),Z4576,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1896,Z5523,Z1896,Z1896⟩,⟨(R u63 Z2814 63),Z6817,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1282,Z4823,Z1282,Z1282⟩,⟨(R u108 Z2223 108),Z5853,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z3003 106),(R Z7131 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4020,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1407,(R (R Z5062 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2382,Z6248,Z2382,Z2382⟩,⟨(R u127 Z3164 127),(R (R Z7277 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4236 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5243 u20 20) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2571 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R Z7744 u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4356,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1733 u42 42),(R (R Z5267 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2652,(R (R Z6650 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z194,Z3632,Z194,Z194⟩,⟨(R Z1072 u86 86),Z4688,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1946 u6 6) u40 40),Z5585,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R Z2881 u24 24),Z6859,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,Z4916,Z1317,Z1317⟩,⟨(R u108 Z2287 108),(R Z5992 u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3056 127),(R Z7172 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z608,Z4100,Z608,Z608⟩,⟨(R Z1444 u84 84),Z5143,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6326,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3222 94),(R (R Z7363 u40 40) u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),Z4440,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1791,(R (R Z5288 u20 20) u84 84),Z1791,Z1791⟩,⟨(R Z2695 u84 84),(R Z6746 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u70 Z284 70),Z3682,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u88 Z1165 88),Z4747,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2095,Z5746,Z2095,Z2095⟩,⟨(R u49 Z2932 49),(R Z7043 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z486,Z3878,Z486,Z486⟩,⟨Z1343,(R (R Z4934 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2339,(R Z6130 u98 98),Z2339,Z2339⟩,⟨Z3101,(R (R Z7220 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),Z4168,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5208 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6446,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u1 Z92 1)⟩,⟨(R u22 Z881 22),Z4520,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5310 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2755,(R (R Z6772 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z318 15),Z3735,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1239,(R (R Z4780 u20 20) u84 84),Z1239,Z1239⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5784,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2987,Z7095,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z518 15),Z3966,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨Z2363,(R Z6196 u98 98),Z2363,Z2363⟩,⟨(R u63 Z3125 63),(R (R Z7255 u98 98) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4210 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5230 u20 20) u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2541,(R Z6537 u98 98),Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z7604,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z156,Z3581,Z156,Z156⟩,⟨(R Z964 u84 84),Z4592,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,Z5542,Z1905,Z1905⟩,⟨(R u63 Z2826 63),Z6825,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3774,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1287,Z4844,Z1287,Z1287⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨(R u106 Z3007 106),(R Z7136 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z568,Z4040,Z568,Z568⟩,⟨(R Z1416 u20 20),(R (R Z5067 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u106 Z2386 106),(R (R Z6265 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3177,(R Z7292 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4240 u20 20) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5247 u20 20) u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2595 49),(R Z6596 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3319,Z7663,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R (R (R (R Z7752 u40 40) u98 98) u104 104) u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4376,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1737 u42 42),(R (R Z5272 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2664,Z6670,Z2664,Z2664⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3639,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4704,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z1990,Z5668,Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6867 u40 40) u104 104) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1321 94),Z4920,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2300,(R (R Z6004 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3068,(R (R Z7181 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,⟨(R Z1468 u30 30),Z5152,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6410 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),(R (R Z7380 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R (R Z7799 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4460,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,(R (R Z5298 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2699 u84 84),Z6751,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3688,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u88 Z1216 88),Z4756,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),Z5750,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),Z7049,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3882,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1366,Z4970,Z1366,Z1366⟩,⟨Z2343,(R (R Z6143 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3108,Z7229,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),Z4184,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1530 94),(R (R Z5213 u20 20) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2527 113),Z6460,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z7484 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,(R Z7849 u118 118),(R u65 Z116 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4540,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5422,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u22 Z2766 22),Z6792,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3747,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1260,Z4799,Z1260,Z1260⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5802,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z2991 u42 42),Z7104,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3984 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1394,Z5051,Z1394,Z1394⟩,⟨(R Z2374 u42 42),(R (R Z6206 u40 40) u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3138 63),Z7262,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4215 u20 20) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5234 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3591,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,Z4612,Z969,Z969⟩,⟨Z1913,Z5553,Z1913,Z1913⟩,⟨(R u127 Z2840 127),(R Z6839 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3799,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1292,Z4859,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5872,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u106 Z3011 106),Z7144,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z582,(R (R Z4054 u20 20) u84 84),Z582,Z582⟩,⟨Z1423,(R (R Z5071 u20 20) u84 84),Z1423,Z1423⟩,⟨Z2390,Z6272,Z2390,Z2390⟩,⟨Z3198,(R (R Z7300 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4248 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R (R Z5254 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2609 49),Z6608,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R Z7687 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4324,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5259 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z178,Z3614,Z178,Z178⟩,⟨(R u22 Z1031 22),Z4636,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1923,Z5563,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6847 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1303,Z4899,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5959,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3024 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,⟨Z1432,Z5110,Z1432,Z1432⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨(R Z3203 u30 30),(R (R Z7336 u40 40) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,(R Z7765 u98 98),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4404,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1773,(R (R Z5277 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2678,Z6735,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4724,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,Z5723,Z2016,Z2016⟩,⟨(R u49 Z2917 49),(R Z6881 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z471,Z3863,Z471,Z471⟩,⟨(R u94 Z1327 94),(R (R Z4926 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2316,Z6107,Z2316,Z2316⟩,⟨(R Z3092 u44 44),(R Z7192 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4136,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1479 94),Z5164,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2504 u104 104),(R (R Z6423 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),Z7422,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3493,(R Z7815 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R Z5303 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3716,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4766,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),Z5759,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),Z7064,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3918,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1376,Z5003,Z1376,Z1376⟩,⟨Z2350,(R Z6164 u118 118),Z2350,Z2350⟩,⟨(R u108 Z3113 108),Z7237,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R (R Z4198 u20 20) u84 84),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u94 Z1539 94),(R (R Z5221 u20 20) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2532 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z7589 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z938 u20 20),Z4560,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1880,Z5486,Z1880,Z1880⟩,⟨Z2774,Z6814,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1268,Z4820,Z1268,Z1268⟩,⟨(R Z2212 u44 44),Z5815,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2998,(R Z7128 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z551 79),Z4008,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5059 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u106 Z2379 106),Z6232,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3154 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R (R Z4224 u20 20) u84 84),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5239 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6566 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3296 127),(R Z7648 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3393,(R (R Z7739 u98 98) u118 118),(R u1 Z11 1)⟩,⟨(R u79 Z751 79),Z4340,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5264 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3618,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1065,Z4676,Z1065,Z1065⟩,⟨Z1932,Z5578,Z1932,Z1932⟩,⟨Z2860,Z6852,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3831,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1314 u30 30),Z4907,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5980,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3049 127),(R Z7168 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4088,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1441 u84 84),Z5139,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6316,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,(R (R (R Z7355 u40 40) u98 98) u104 104),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R (R Z7769 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4428,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1787,(R (R Z5282 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2687,(R (R Z6741 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u70 Z275 70),Z3665,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u88 Z1159 88),(R (R Z4734 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),Z5739,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),Z7038,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3873,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1333 94),(R (R Z4931 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨(R Z3097 u44 44),Z7215,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4152,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1483 94),Z5186,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2515 49),Z6434,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z7431,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R (R Z7827 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4512,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R (R Z5307 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2744 113),(R Z6762 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4775 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5779,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2976,(R (R Z7075 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z506,Z3942,Z506,Z506⟩,⟨Z1383,Z5026,Z1383,Z1383⟩,⟨Z2357,Z6176,Z2357,Z2357⟩,⟨(R u108 Z3117 108),(R Z7251 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R (R Z4204 u20 20) u84 84),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5226 u20 20) u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2536 113),(R Z6488 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R (R Z7595 u98 98) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z943,Z4580,Z943,Z943⟩,⟨Z1899,Z5527,Z1899,Z1899⟩,⟨(R u63 Z2815 63),(R Z6819 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3765,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1283,Z4825,Z1283,Z1283⟩,⟨(R u108 Z2224 108),Z5856,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3004,(R Z7133 u98 98),Z3004,Z3004⟩⟩,⟨⟨Z562,Z4028,Z562,Z562⟩,⟨Z1410,(R (R Z5063 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2383,(R Z6256 u98 98),Z2383,Z2383⟩,⟨(R u127 Z3165 127),(R Z7288 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4237 u20 20) u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5244 u20 20) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2576 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3300 127),Z7657,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R (R (R Z7748 u40 40) u98 98) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4360,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1734 u42 42),(R (R Z5268 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2655,(R (R Z6651 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1074 u86 86),Z4692,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1948 u6 6) u40 40),Z5587,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6863 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1318,Z4917,Z1318,Z1318⟩,⟨(R u108 Z2288 108),Z5996,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3057 127),Z7175,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4104,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1445 u84 84),Z5144,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6346,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3224 u118 118),(R Z7368 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R Z7781 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4448,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1797,(R (R Z5289 u20 20) u84 84),Z1797,Z1797⟩,⟨(R Z2696 u84 84),Z6747,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u70 Z286 70),Z3683,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1167,(R (R Z4751 u20 20) u84 84),Z1167,Z1167⟩,⟨Z2096,Z5747,Z2096,Z2096⟩,⟨(R u113 Z2940 113),Z7044,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,⟨Z1356,(R (R Z4935 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2340,(R Z6132 u98 98),Z2340,Z2340⟩,⟨(R u108 Z3105 108),Z7224,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R (R Z5209 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R (R Z7831 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u22 Z882 22),Z4524,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u108 Z1852 108),(R (R Z5311 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u22 Z2757 22),Z6781,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1256,(R (R Z4781 u20 20) u84 84),Z1256,Z1256⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5785,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2988 u42 42),(R Z7097 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z3976,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z5048,Z1390,Z1390⟩,⟨Z2364,Z6200,Z2364,Z2364⟩,⟨(R u63 Z3127 63),(R Z7256 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R (R Z4212 u20 20) u84 84),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5231 u20 20) u84 84),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6540 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z159,Z3582,Z159,Z159⟩,⟨(R Z965 u84 84),Z4600,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1906,Z5548,Z1906,Z1906⟩,⟨Z2829,Z6826,Z2829,Z2829⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3793,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1288,Z4854,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5869,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u106 Z3008 106),(R (R Z7138 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z576,Z4044,Z576,Z576⟩,⟨(R Z1418 u20 20),(R (R Z5068 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2387 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3182,Z7294,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4242 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5248 u20 20) u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,(R Z7665 u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R (R (R Z7753 u40 40) u98 98) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4380,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R (R Z5273 u20 20) u84 84),Z1765,Z1765⟩,⟨(R Z2670 u20 20),Z6672,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3641,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),Z4708,(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30)⟩,⟨(R Z1999 u40 40),Z5679,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2892 88),(R (R Z6868 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,⟨Z1323,(R (R Z4922 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2302,Z6006,Z2302,Z2302⟩,⟨Z3071,Z7182,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,⟨(R Z1469 u30 30),Z5153,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2477 u44 44),(R Z6412 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R (R Z7800 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z794 79),Z4464,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1812,(R (R Z5299 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2700,Z6752,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z295 70),Z3697,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u88 Z1217 88),Z4757,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2108 u42 42),Z5752,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),Z7050,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,⟨Z1369,Z4974,Z1369,Z1369⟩,⟨Z2344,(R (R Z6144 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u108 Z3109 108),(R (R Z7231 u40 40) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z669,Z4188,Z669,Z669⟩,⟨(R u94 Z1532 94),(R (R Z5214 u20 20) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2528 113),Z6464,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4544,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨Z2767,Z6806,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1261,Z4813,Z1261,Z1261⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨Z2992,(R Z7105 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z543 79),Z3992,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1395,Z5052,Z1395,Z1395⟩,⟨(R u106 Z2375 106),(R (R Z6207 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3140 63),Z7264,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R (R Z4216 u20 20) u84 84),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5235 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6546 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z7631,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3593,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,Z4616,Z1023,Z1023⟩,⟨Z1918,Z5555,Z1918,Z1918⟩,⟨(R u127 Z2841 127),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3813,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1296,Z4866,Z1296,Z1296⟩,⟨(R u108 Z2275 108),Z5890,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3013,(R (R Z7145 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4056 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1424,(R (R Z5072 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u106 Z2391 106),Z6280,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3199 u30 30),Z7306,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4250 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1652 88),(R (R Z5255 u20 20) u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R (R Z7672 u40 40) u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R Z7733 u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),Z4328,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5260 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3615,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1049,Z4640,Z1049,Z1049⟩,⟨Z1924,Z5565,Z1924,Z1924⟩,⟨(R u127 Z2852 127),Z6848,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,Z4903,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5960,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4080,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1433,Z5111,Z1433,Z1433⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6304,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,Z7339,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R (R Z7766 u98 98) u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4408,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1774,(R (R Z5279 u20 20) u84 84),Z1774,Z1774⟩,⟨Z2679,Z6736,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z237 65),Z3651,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4728,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2024 u104 104),Z5724,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6882,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z480,Z3864,Z480,Z480⟩,⟨Z1329,(R (R Z4927 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2318,Z6108,Z2318,Z2318⟩,⟨(R Z3094 u44 44),Z7194,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4140,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 Z1480 94),Z5178,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2509 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z7424 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R (R Z7819 u40 40) u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R (R Z5304 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6758,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4770 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2135,Z5760,Z2135,Z2135⟩,⟨Z2961,(R Z7066 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z501 106),Z3922,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1377,Z5008,Z1377,Z1377⟩,⟨Z2351,Z6166,Z2351,Z2351⟩,⟨(R u108 Z3114 108),(R Z7248 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4199 u20 20) u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u94 Z1542 94),(R (R Z5222 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2533 113),Z6470,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z939 u20 20),Z4568,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1886,Z5502,Z1886,Z1886⟩,⟨Z2806,Z6815,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,Z4821,Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z5824,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3001 106),(R Z7129 u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4012,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R (R Z5060 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z6236,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3162 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4232 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5241 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6568 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R Z7649 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,(R Z7740 u98 98),(R u1 Z15 1)⟩,⟨(R u79 Z752 79),Z4348,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1724,(R (R Z5265 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u113 Z2636 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3619,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1070 u86 86),Z4680,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1941,Z5580,Z1941,Z1941⟩,⟨Z2870,Z6855,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1315 94),Z4909,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2285 108),Z5984,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3050 127),(R Z7170 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4092,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1442 u84 84),Z5140,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6322 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3216 94),(R Z7358 u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z7772,(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4432,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1788,(R (R Z5283 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2690,Z6744,Z2690,Z2690⟩⟩,⟨⟨(R u70 Z277 70),Z3672,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u88 Z1161 88),Z4737,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2029,Z5742,Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z7040,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3874,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1338,(R (R Z4932 u20 20) u84 84),Z1338,Z1338⟩,⟨Z2331,Z6120,Z2331,Z2331⟩,⟨Z3099,(R Z7217 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4156,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5188,Z1490,Z1490⟩,⟨(R u49 Z2516 49),(R Z6442 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4516,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,(R (R Z5308 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2745 113),Z6763,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3724,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z4778 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z5781,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2978,Z7078,Z2978,Z2978⟩⟩,⟨⟨Z512,Z3950,Z512,Z512⟩,⟨Z1387,Z5027,Z1387,Z1387⟩,⟨Z2358,Z6184,Z2358,Z2358⟩,⟨Z3119,(R Z7253 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R (R Z4206 u20 20) u84 84),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u94 Z1549 94),(R (R Z5227 u20 20) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2537 113),Z6492,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z7596 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z150,Z3575,Z150,Z150⟩,⟨Z960,Z4584,Z960,Z960⟩,⟨Z1900,Z5529,Z1900,Z1900⟩,⟨(R u63 Z2820 63),Z6820,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3771,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1285,Z4840,Z1285,Z1285⟩,⟨(R u108 Z2225 108),Z5859,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3005 106),(R Z7134 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z565,Z4032,Z565,Z565⟩,⟨Z1413,(R (R Z5064 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨(R u127 Z3166 127),(R Z7290 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4238 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1629 u30 30),(R (R Z5245 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6580,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3317,(R Z7658 u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R (R (R Z7750 u40 40) u98 98) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4364,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1735,(R (R Z5269 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2658,(R (R Z6652 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1075,Z4696,Z1075,Z1075⟩,⟨(R u70 Z1959 70),Z5608,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6865 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1319 94),Z4918,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u108 Z2293 108),(R (R Z6002 u40 40) u104 104),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3062 127),Z7176,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4108,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1446 u84 84),Z5146,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R (R Z7370 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R Z7792 u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4452,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1798,(R (R Z5290 u20 20) u84 84),Z1798,Z1798⟩,⟨(R Z2697 u84 84),Z6748,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u70 Z288 70),Z3684,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1171,Z4753,Z1171,Z1171⟩,⟨(R Z2104 u42 42),Z5748,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),Z7045,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3880,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1363,(R (R Z4936 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2341,Z6136,Z2341,Z2341⟩,⟨Z3106,(R Z7225 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),Z4176,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1527 94),(R (R Z5211 u20 20) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2525 113),(R Z6454 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u1 Z104 1)⟩,⟨(R Z888 u20 20),Z4532,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z1853 108),(R (R Z5312 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2761,(R Z6783 u98 98),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1257,(R (R Z4782 u20 20) u84 84),Z1257,Z1257⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5787,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2989 u42 42),Z7098,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),Z3980,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1392,Z5049,Z1392,Z1392⟩,⟨Z2368,Z6204,Z2368,Z2368⟩,⟨(R u63 Z3128 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4213 u20 20) u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1553,(R (R Z5232 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2543 49),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R Z7615 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3585,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z966 u84 84),Z4604,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5550,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6827 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3794,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1290,Z4855,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5870,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3009,Z7139,Z3009,Z3009⟩⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,⟨(R Z1420 u20 20),(R (R Z5069 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2388,(R (R Z6267 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3188,Z7295,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4244 u20 20) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5249 u20 20) u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2597 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R (R Z7669 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R Z7755 u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4384,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R (R Z5274 u20 20) u84 84),Z1770,Z1770⟩,⟨(R Z2671 u20 20),(R Z6710 u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3642,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),Z4712,(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30)⟩,⟨(R Z2001 u40 40),Z5708,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),Z6870,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1324,(R (R Z4923 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2312,Z6026,Z2312,Z2312⟩,⟨Z3073,(R Z7186 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4122 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u30 30),Z5155,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2478 u40 40),Z6416,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),(R Z7395 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3467,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨Z810,Z4468,Z810,Z810⟩,⟨Z1813,(R (R Z5300 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2701 49),(R Z6754 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3699,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u88 Z1218 88),Z4760,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),Z5755,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2953 113),(R Z7051 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨Z1370,Z4975,Z1370,Z1370⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3110,Z7234,Z3110,Z3110⟩⟩,⟨⟨Z671,(R (R Z4194 u20 20) u84 84),Z671,Z671⟩,⟨(R u94 Z1533 94),(R (R Z5218 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2529 113),(R (R Z6465 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7575,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4548,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1873,Z5427,Z1873,Z1873⟩,⟨(R u22 Z2768 22),(R Z6808 u98 98),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1262,Z4814,Z1262,Z1262⟩,⟨Z2204,Z5810,Z2204,Z2204⟩,⟨(R u106 Z2994 106),(R (R Z7111 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z544 79),Z3996,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1397,Z5053,Z1397,Z1397⟩,⟨Z2376,(R (R Z6208 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u127 Z3151 127),(R (R Z7265 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4218 u20 20) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5236 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6548 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z7643 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3595,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1025 22),Z4620,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1919,Z5556,Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z6844 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3820,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1297,Z4875,Z1297,Z1297⟩,⟨(R u108 Z2276 108),(R Z5915 u98 98),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩,⟨⟨(R Z590 u44 44),Z4064,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1426,Z5096,Z1426,Z1426⟩,⟨(R u106 Z2392 106),(R Z6288 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3200 u30 30),(R (R Z7325 u40 40) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4252 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R (R Z5256 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z7683 u118 118),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33893 ok33893)
