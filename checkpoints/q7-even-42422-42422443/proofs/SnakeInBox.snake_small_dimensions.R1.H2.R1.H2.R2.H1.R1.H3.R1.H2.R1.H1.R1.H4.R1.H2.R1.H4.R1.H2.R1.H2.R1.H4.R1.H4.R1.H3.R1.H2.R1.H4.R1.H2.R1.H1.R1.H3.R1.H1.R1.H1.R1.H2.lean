import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24797 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 1269903) (lf 10201169944) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 882795693293994020) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 1062930883168403476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913991695749628042) (lf 12214255656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2040033) (lf 15570034780) (lf 2040033) (lf 2040033)) (node (lf 16980599019) (lf 9002857875967457067046) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187983) (lf 1335372) (lf 1187983) (lf 1187983)) (node (lf 134702322458773) (lf 12214403126) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990887) (lf 8707709954294892953608) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 1098993770148298834) (lf 2105597) (lf 2105597))) (node (node (lf 10268893333) (lf 1135020368882270286) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 1080987063388209224) (lf 139100906021045) (lf 139100906021045)) (node (lf 1941613) (lf 945832893736435724) (lf 1941613) (lf 1941613)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1319065) (lf 8265123213309972791320) (lf 1319065) (lf 1319065)) (node (lf 13893197967) (lf 122606955757610) (lf 13893197967) (lf 13893197967)) (node (lf 16980549861) (lf 9002812838871671652388) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 98961147199528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 999919527894007962) (lf 7453115184498247565320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329235005) (lf 8707755008982864412714) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 16643981384) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906709733) (lf 127552476381192) (lf 15906709733) (lf 15906709733)) (node (lf 3260685) (lf 9002920938456868274236) (lf 3260685) (lf 3260685))) (node (node (lf 6107144219) (lf 9664004112) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 8855446081551400173658) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 1044925283435839508) (lf 1957999) (lf 1957999)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 100066027552796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033618214931) (lf 122608163717180) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 9002893903664964468772) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474236461060) (lf 327715) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929043885775664726162) (lf 123151745384488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492374438441861148) (lf 828752500516749320) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606910140) (lf 9002893911361545863218) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12147925139) (lf 963877534721294388) (lf 12147925139) (lf 12147925139)) (node (lf 1116994424628740248) (lf 131956025983066) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577798375) (lf 7231862344203410636812) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1099005865581510724) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 122604674056200) (lf 47834058006599) (lf 47834058006599)) (node (lf 202317723713644) (lf 801722103706828820) (lf 202317723713644) (lf 202317723713644)) (lf 3539279))) (node (node (node (lf 4765048839) (lf 89619861930000) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 981870486714122268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443285653) (lf 122608834805830) (lf 16443285653) (lf 16443285653)) (node (lf 17249018101) (lf 9003074047650059616292) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 123158389325864) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 117659421818926) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 7231925392399170682888) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 891820490707484740) (lf 2105567) (lf 2105567))) (node (node (lf 14429659287) (lf 113262784528456) (lf 14429659287) (lf 14429659287)) (node (lf 846779546229620890) (lf 981883680853688372) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136355549880548) (lf 1062950676525318156) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162411) (lf 129757942218844) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228684) (lf 85772107743256) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663051) (lf 127558315245580) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 8707709960891962720276) (lf 1990771) (lf 1990771)) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 999887088542466190) (lf 123155503644696) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59928551710733) (lf 122606553104420) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798452) (lf 6936723459416915230756) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 79174032212100) (lf 107212584878104) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049810447) (lf 13825065000) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 134155384815708) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044950573411614758) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187981) (lf 13826023502) (lf 1187981) (lf 1187981)) (node (lf 9002839869819446395028) (lf 123157516910646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925315) (lf 882780299929878536) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 129757942841452) (lf 2105585) (lf 2105585))) (node (node (lf 88520954912905) (lf 1008926176385433690) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091037) (lf 1008923970718318668) (lf 16980091037) (lf 16980091037)) (node (lf 13429734148749317144652) (lf 1062926485121892364) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 9298239960631389061144) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 97862910967858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 127555698196516) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476885643) (lf 878301993364799516) (lf 11476885643) (lf 11476885643)) (node (lf 1974417) (lf 1008905279020367912) (lf 1974417) (lf 1974417)) (node (lf 53332555817037) (lf 9002641686692668473352) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 101167015886898) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 107214061240366) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 14630469708) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443613413) (lf 1099005861554978824) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 1062952873400959036) (lf 3440913) (lf 3440913))) (node (node (lf 12550643867) (lf 1080943082922639376) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 630578720997998600) (lf 1614019) (lf 1614019)) (node (lf 7449927727) (lf 828753600833699860) (lf 7449927727) (lf 7449927727)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 113260167282716) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470512453668770955282) (lf 891820484734795844) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 909817290856939556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 107214061027368) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834789) (lf 981902372551442472) (lf 33538661834789) (lf 33538661834789)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 909824987438334002) (lf 1056887) (lf 1056887))) (node (node (lf 12147957909) (lf 837769597188259894) (lf 12147957909) (lf 12147957909)) (node (lf 67623924949035) (lf 138553498501216) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 8707601870102859120652) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 127556637130822) (lf 3440927) (lf 3440927))) (node (node (lf 85837127537679366701088780) (lf 927820693310603280) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98530627489893313900199942) (lf 666609717040283660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192107241) (lf 882806691967041556) (lf 132507192107241) (lf 132507192107241)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 963877532305375248) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 981870486714155036) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834326425623) (lf 945866978798223434) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 828760199111524390) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 138551552344104) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460787) (lf 138550143057966) (lf 134702859460787) (lf 134702859460787)) (node (lf 843877) (lf 9002812823478508863496) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1062957276547874884) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 136352529055816) (lf 14429642887) (lf 14429642887)) (node (lf 1126002723126591642) (lf 8265123228703135580212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315742763) (lf 1044938477038698508) (lf 7315742763) (lf 7315742763)) (lf 3440943)) (node (node (lf 270351) (lf 8855139800492854706200) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 747678908379611156) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332403) (lf 1044942875622146068) (lf 8255332403) (lf 8255332403)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 810731500642664472) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468941) (lf 882796792805621798) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905641320629) (lf 7748398213060121411620) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1138699) (lf 981891931351760920) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 16107044904) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 134155989672052) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 846777896424407082) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 14631329882) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 12482871354) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 7453376393276635529224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 882808887232200764) (lf 3219847) (lf 3219847))) (node (node (lf 12416393365) (lf 1117024662070427760) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 1135026961187029068) (lf 516143) (lf 516143)) (node (lf 139104396091627) (lf 9003074034455920082956) (lf 139104396091627) (lf 139104396091627)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 85766739132444) (lf 1351843) (lf 1351843)) (node (lf 16175079569) (lf 108863999959110) (lf 16175079569) (lf 16175079569)) (node (lf 7986896983) (lf 7453331372673524531236) (lf 7986896983) (lf 7986896983))) (node (node (lf 1155085) (lf 927848736091652124) (lf 1155085) (lf 1155085)) (node (lf 32439150206995) (lf 113254932742184) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133398229021) (lf 6936642379230459625480) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180221) (lf 7231970451485188653106) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182728842672787832836) (lf 1080971124630487086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639157) (lf 16912449612) (lf 12416639157) (lf 12416639157)) (node (lf 16443547813) (lf 6567707499954620760076) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 9003074060844199149628) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 100065222246416) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 801715506838388744) (lf 1613893) (lf 1613893)) (node (lf 16175194319) (lf 7231889370199221420052) (lf 16175194319) (lf 16175194319)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 107212047712272) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 131951865233436) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728709) (lf 107758515617860) (lf 1728709) (lf 1728709)) (node (lf 206716307161204) (lf 945846087875969060) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85771571798148) (lf 107214866432040) (lf 85771571798148) (lf 85771571798148)) (node (lf 64324987412517) (lf 1080987063388209192) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843423) (lf 828753600028393480) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 127555294953522) (lf 1007727) (lf 1007727))) (node (node (lf 12147925125) (lf 1116992774085738550) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648923) (lf 810743595539005486) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870068535266164902) (lf 6936777489418304241676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 9002956974950468698186) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 1134986279256686608) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575865442498) (lf 882782499154460684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974511) (lf 127555698065428) (lf 1974511) (lf 1974511)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 13355901063) (lf 13355901063)) (node (lf 32438747488267) (lf 8043744272225569259548) (lf 32438747488267) (lf 32438747488267)) (node (lf 16577650887) (lf 127558315753546) (lf 16577650887) (lf 16577650887)) (node (lf 16712016057) (lf 9002812839971183280166) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 12080218164) (lf 103916265447589) (lf 103916265447589)) (node (lf 942187) (lf 945857085945036808) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 127556637884486) (lf 8658067569) (lf 8658067569))) (node (node (lf 13745439023113) (lf 119859854393420) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 117653516157000) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 882782498953134092) (lf 15906726091) (lf 15906726091)) (lf 3227955)) (node (node (lf 778263) (lf 83567984312344) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 909808494965243924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 1044943975133790228) (lf 16443662515) (lf 16443662515)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3228021) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 927825091357114392) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339945998) (lf 127554489671718) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028021) (lf 7231925407792333471780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2885804043) (lf 1135014318682636312) (lf 2885804043) (lf 2885804043)) (node (lf 16040452263) (lf 95662343831592) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 6567671468958578475016) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558109) (lf 9002857878166480322602) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 14362001480) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693605) (lf 1044946173351772168) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1044943977818144828) (lf 3293443) (lf 3293443))) (node (node (lf 12416393353) (lf 6641512492847125954576) (lf 12416393353) (lf 12416393353)) (node (lf 1515681) (lf 8855401038958056620110) (lf 1515681) (lf 1515681)) (node (lf 131957302051044) (lf 7231862348601457147924) (lf 131957302051044) (lf 131957302051044)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1080949679992406044) (lf 1351717) (lf 1351717)) (node (lf 131956429406352) (lf 134152767570015) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130791) (lf 7453367401470543560740) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 1008913529384468508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 136347495497768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057693) (lf 1044916486537379848) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 8707709977384637136946) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182836931263069331460) (lf 878304193998700596) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16711622839) (lf 119861129461846) (lf 16711622839) (lf 16711622839)) (node (lf 7449927751) (lf 1044916486805815308) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 8707773037675025088580) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 117657408552976) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 891787499385962504) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040714415) (lf 7231925398996240449556) (lf 16040714415) (lf 16040714415)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 810737552788455440) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 810733699934355484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16443400341) (lf 1062957271447494724) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 1062939679261425700) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301723147) (lf 13086851112) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 100067235512366) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 7453250292487068925960) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 103366441795644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393243) (lf 837768491569725492) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117024664621465828) (lf 909828289194442764) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 1099005865984163914) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 8265123208911926280208) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 945832893937762316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974509) (lf 7453331363877431509012) (lf 1974509) (lf 1974509)) (lf 3391835))) (node (node (node (lf 40133852209159) (lf 13087473688) (lf 40133852209159) (lf 40133852209159)) (node (lf 837765199679471754) (lf 9298140883638609985564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2040023) (lf 122609640112210) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 127555698212902) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 13087752250) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702591025317) (lf 123157382692916) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990885) (lf 1098979473275912200) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 127556906319946) (lf 8657969249) (lf 8657969249))) (node (node (lf 1261025489527685128) (lf 963883583041880142) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12685107381) (lf 963883575726948424) (lf 12685107381) (lf 12685107381)) (node (lf 16846250187) (lf 1044943974596919308) (lf 16846250187) (lf 16846250187)) (lf 3359031)) (node (node (lf 1319063) (lf 98966247473176) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 127553281712148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 8707773011286746021908) (lf 16846315699) (lf 16846315699)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 1826971) (lf 113259898847256) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 891802892548751396) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 1062977065341255700) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 40134926082057) (lf 878304192119652376) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 12482723880) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 15571083356) (lf 1843353) (lf 1843353)) (node (lf 16980599003) (lf 1044942876830105638) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731940489) (lf 622659) (lf 9731940489) (lf 9731940489)) (node (lf 6936804533563976614036) (lf 12214435894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892547) (lf 9002857859474782650376) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 15570763868) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094462601) (lf 981902379597906006) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021021) (lf 963883575726948428) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930637) (lf 1044950571666784268) (lf 68727060930637) (lf 68727060930637)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 1319057) (lf 9298140881439586730008) (lf 1319057) (lf 1319057)) (node (lf 16040714439) (lf 127554758107178) (lf 16040714439) (lf 16040714439)) (node (lf 139104664461493) (lf 846777896021753892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 927840484519739432) (lf 1433745) (lf 1433745)) (node (lf 1126021967331868826) (lf 630578720796672008) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68726792364093) (lf 1062977066817650730) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 878300895061114926) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 16912449608) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443580645) (lf 1062924286098636808) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 945859282015502396) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 810727101253877776) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 9150593986731289870426) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 8707601874500905631764) (lf 7584211051) (lf 7584211051)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 1335363) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 102265050841116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470512453668972421186) (lf 127555965804604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 1044943976207532068) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720907) (lf 1335336) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 981897974504865832) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839492372788972978204) (lf 6936714436824497684488) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1139548161054703804) (lf 891810588928819250) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99516339658901) (lf 981891933230809140) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 7453223273088327909388) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 909835982554611782) (lf 3473693) (lf 3473693))) (node (node (lf 51129237020685) (lf 810727102596153360) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687899719) (lf 127552476405768) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657395039200723052) (lf 1044932980017348628) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 107212047974416) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1134992876326420508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134154513055892) (lf 127556637155398) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956283577) (lf 6936741474914936373286) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892722831) (lf 131954482479144) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025331) (lf 123156980039726) (lf 134702591025331) (lf 134702591025331)) (node (lf 1585337444088922144) (lf 801715506637062152) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 909834889216999492) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 117660831105096) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486450858) (lf 1008905279020564532) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925227) (lf 1098979473544347660) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 134155988795484) (lf 3244331) (lf 3244331))) (node (node (lf 846763051944411276) (lf 702645109854011416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 50033081294923) (lf 1062926485121916940) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 9002857866071852417044) (lf 7852679251) (lf 7852679251)) (lf 3277149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 131951596797976) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 127554355453988) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936103172250566708) (lf 8707610890496253411364) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 83572078723204) (lf 927848735823216664) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142328850567594852390) (lf 14362001448) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 129757942218847) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 127554489647142) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187977) (lf 14362632278) (lf 1187977) (lf 1187977)) (node (lf 9002857884217955877012) (lf 131953610063926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925283) (lf 1044942874816839688) (lf 1925283) (lf 1925283)) (node (lf 2105569) (lf 134155989352564) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349909) (lf 1117012567442522202) (lf 101715631349909) (lf 101715631349909)) (node (lf 1135011022429913244) (lf 1080981565829988428) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13429788193594314408012) (lf 1098955282677727244) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 9298275989428408090648) (lf 319523) (lf 319523)) (node (lf 16175079631) (lf 122607492628530) (lf 16175079631) (lf 16175079631)) (node (lf 2023543) (lf 1062950678135930916) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 878304192388087836) (lf 13624369291) (lf 13624369291)) (node (lf 16107552912) (lf 1135006070465789992) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057755) (lf 6051198663690790535176) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 127555698311218) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944596496403) (lf 107214061273134) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 15033172044) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15906676933) (lf 9003074032256896827400) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 1098981670956793916) (lf 3457297) (lf 3457297))) (node (node (lf 14698127515) (lf 1134986279256391696) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 666607518017028104) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 734172510832263184) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 117658213859356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698602707) (lf 909834883244310596) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 1044946175230820388) (lf 2039929) (lf 2039929))) (node (node (lf 79174300680324) (lf 107214463729704) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661834773) (lf 1008923970718318632) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 9002749773083725561864) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 9002920932959310135346) (lf 1056879) (lf 1056879))) (node (node (lf 99516339626117) (lf 878304194132918326) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665754) (lf 136355548954736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 828753600296828940) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 1062977068696698950) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280084) (lf 963849490866470928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 738667311078342668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194349) (lf 891813891221798932) (lf 16175194349) (lf 16175194349)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 981891930814890000) (lf 11208351879) (lf 11208351879)) (node (lf 162730472685576) (lf 1008892084881031196) (lf 162730472685576) (lf 162730472685576)) (node (lf 12618104422856248672278) (lf 111057050501194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 6936777503711955402790) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892706439) (lf 11678277678) (lf 13892706439) (lf 13892706439)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 876645) (lf 882806691161735176) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 1098986073566904388) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 138551552344136) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 8265123229802647207990) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 8707709956493916209164) (lf 7181262891) (lf 7181262891)) (lf 3457327)) (node (node (lf 778273) (lf 9150287705672744402968) (lf 778273) (lf 778273)) (node (lf 99739700883462732043010058) (lf 846758098034458644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 8707745989688981749780) (lf 7718199347) (lf 7718199347)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 810731500911099928) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 945847187588923430) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 1044928583044513828) (lf 16980549875) (lf 16980549875))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 16643981352) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357961242) (lf 5460866824533992112136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 127555698245674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258023) (lf 131953878499386) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 891787499184635912) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 1044942878306500668) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 1135039060579942512) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548473) (lf 1080987063388209228) (lf 1548473) (lf 1548473)) (node (lf 139104396091621) (lf 6567779561946705330196) (lf 139104396091621) (lf 139104396091621)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 927827290380107804) (lf 1368227) (lf 1368227)) (node (lf 16107962574) (lf 14966784092) (lf 16107962574) (lf 16107962574)) (node (lf 7986798647) (lf 846766896073637924) (lf 7986798647) (lf 7986798647))) (node (node (lf 42333143932939) (lf 963877533110681628) (lf 42333143932939) (lf 42333143932939)) (node (lf 63225878454323) (lf 119852807815208) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605853) (lf 7453151213295266594824) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 7453331380370105925682) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182836931263069331474) (lf 1116999921649516590) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107974297) (lf 131955220676686) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369543845) (lf 828743704692031500) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 7453376426261984362564) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 9664266256) (lf 14698373275) (lf 14698373275)) (node (lf 55530505183301) (lf 101164197077000) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194287) (lf 765693306687799316) (lf 16175194287) (lf 16175194287)) (lf 3260747))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 136349911810076) (lf 56628003282983) (lf 56628003282983)) (node (lf 2007251) (lf 122608700588100) (lf 2007251) (lf 2007251)) (node (lf 206716776947830) (lf 1044950573277397028) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 1171471) (lf 10939334696) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1117015860944044072) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 1044926382142177288) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1098976173398655026) (lf 974959) (lf 974959))) (node (node (lf 6641530511650192507012) (lf 1135014320695902262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001394393267) (lf 95662612480046) (lf 138001394393267) (lf 138001394393267)) (node (lf 136905372803303) (lf 9002812825677532119052) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 127556905566282) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186381) (lf 7896134284241535614992) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 1004410478438940684) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177961) (lf 1062950677062189076) (lf 16175177961) (lf 16175177961)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 878287699444989976) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 8855401011470265925660) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430036119) (lf 1062960569982378058) (lf 14430036119) (lf 14430036119)) (node (lf 9445854497302812360888) (lf 882806693175001126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10035172900632860393480) (lf 12215148598) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916265447573) (lf 113261777895476) (lf 103916265447573) (lf 103916265447573)) (node (lf 106994141370981130044981282) (lf 101164197314568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1062958376059502662) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 123156241842252) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570810909) (lf 119852807848008) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726059) (lf 1044942875085275148) (lf 15906726059) (lf 15906726059)) (lf 3277107)) (node (node (lf 778255) (lf 981868287690604568) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 81370034987028) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 9002902902068126203924) (lf 16577880275) (lf 16577880275)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 1319069) (lf 981868287690899480) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339913230) (lf 1062940778773078054) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114405) (lf 7305712384087305895972) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033517067) (lf 107212853018652) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 927837185984806952) (lf 16040452239) (lf 16040452239)) (node (lf 138003407855771) (lf 828739306377019400) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889492573) (lf 1044942877098541098) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 14630469704) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564549) (lf 8707773004689676255240) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 909830484996472892) (lf 3326211) (lf 3326211))) (node (node (lf 6789122479188201341064) (lf 684626313029550096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105529) (lf 9298122896727891165262) (lf 2105529) (lf 2105529)) (node (lf 138554573168874) (lf 7305649324896429572116) (lf 138554573168874) (lf 138554573168874)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 29139809902597) (lf 1134992876326158364) (lf 29139809902597) (lf 29139809902597)) (node (lf 16107962512) (lf 882808887433527356) (lf 16107962512) (lf 16107962512)) (node (lf 16712130775) (lf 882795693092667428) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797105876965343236) (lf 1080971123422527516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 138546787188776) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718491165) (lf 8707529810309797806088) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975724) (lf 9002857882564526833714) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268876947) (lf 107214463893556) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 131955757547606) (lf 12416622745) (lf 12416622745)) (node (lf 7986798663) (lf 8707529812508821061644) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 127556502913092) (lf 3424537) (lf 3424537))) (node (node (lf 33537051025429) (lf 123154966773776) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940561512599404548) (lf 909801897895477256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8855513644349823500462) (lf 7305712375291212873748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440975))) (node (node (node (lf 2617319431) (lf 878300893047848976) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 8043591149838238384156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007237) (lf 1062972120760156228) (lf 2007237) (lf 2007237)) (node (lf 16712130793) (lf 1098968476817260580) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301723143) (lf 113262784528424) (lf 5301723143) (lf 5301723143)) (node (lf 64324987297813) (lf 11677532206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585337444088922204) (lf 1044928581165465608) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105595) (lf 127555966795836) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 1116994973108994106) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 98961147363380) (lf 138001260109995) (lf 138001260109995)) (node (lf 131957033582820) (lf 945857086213472268) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309863) (lf 127557442437202) (lf 3309863) (lf 3309863))) (node (node (lf 6936696433977169445004) (lf 9298140877041540218896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 40136939708425) (lf 76972190040076) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952553) (lf 7748479269057321205780) (lf 17248952553) (lf 17248952553)) (lf 3440987))) (node (node (node (lf 22541666164741) (lf 878297595049787416) (lf 22541666164741) (lf 22541666164741)) (node (lf 1053944579064422562) (lf 9298167905236374257692) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761433) (lf 127557442461778) (lf 1761433) (lf 1761433)) (node (lf 8389615675) (lf 1098979475289178150) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784712) (lf 1335368) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876163) (lf 7231970428395444469768) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1062960575082758218) (lf 17249050873) (lf 17249050873))) (node (node (lf 1261025489527668744) (lf 981897981551394894) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12685107357) (lf 1080981565829988424) (lf 12685107357) (lf 12685107357)) (node (lf 16846250155) (lf 909804096717406220) (lf 16846250155) (lf 16846250155)) (lf 3424567)) (node (node (lf 1319055) (lf 100065759117336) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 127558315311124) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 945837291782946836) (lf 16309182643) (lf 16309182643)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 945846088077295652) (lf 59929625469003) (lf 59929625469003)) (node (lf 13724936103172250681396) (lf 1099005862360285204) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 684626317392527492) (lf 107212584845336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 25841409253391) (lf 589864) (lf 25841409253391) (lf 25841409253391)) (node (lf 2039961) (lf 129749620613212) (lf 2039961) (lf 2039961)) (node (lf 16980598971) (lf 1044943976341749798) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731940489) (lf 1597516) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 113261912113206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 129754720993372) (lf 2105593) (lf 2105593))) (node (node (lf 10268893321) (lf 1117010368419266646) (lf 10268893321) (lf 10268893321)) (node (lf 12685058205) (lf 1008919572671742028) (lf 12685058205) (lf 12685058205)) (node (lf 110016824881924623630630988) (lf 8707809035685718540300) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 15100813457) (lf 9150593950447406153752) (lf 15100813457) (lf 15100813457)) (node (lf 13893165199) (lf 127558315491370) (lf 13893165199) (lf 13893165199)) (node (lf 16980549813) (lf 945857087824085028) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 11476787339) (lf 11476787339)) (node (lf 1974447) (lf 963869282075574312) (lf 1974447) (lf 1974447)) (node (lf 1126021967331803290) (lf 1044912088490803208) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658419804) (lf 846777896961278002) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 878301994572759086) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 13825065036) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638241477) (lf 1098953083654471688) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 9002956967253887303740) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 79169937801232) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 9298167939321234718810) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 9002749779680795328532) (lf 7584211023) (lf 7584211023)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 113262784528419) (lf 11074084997) (lf 11074084997)) (node (lf 98967120789636) (lf 10469572636) (lf 98967120789636) (lf 98967120789636)) (node (lf 12470404365078690807826) (lf 127558315638844) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 9002902910864219226148) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720901) (lf 548904) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1080977167783411752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441746460) (lf 7453223270889304653832) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609204256956) (lf 1044943977147056178) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10537345173) (lf 1008913530995081268) (lf 10537345173) (lf 10537345173)) (node (lf 33539064487979) (lf 131956428636256) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 738667310877016076) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 1044946177512521798) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569877) (lf 810727102864588816) (lf 51131384569877) (lf 51131384569877)) (node (lf 47833655336967) (lf 127558315212808) (lf 47833655336967) (lf 47833655336967)) (node (lf 202318730371182) (lf 9002812830075578630164) (lf 202318730371182) (lf 202318730371182)) (lf 3195219))) (node (node (node (lf 10134560903) (lf 107212048007184) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 927827290380402716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761367) (lf 127558315720774) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 1044928583178731558) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222795) (lf 136350381572136) (lf 11745222795) (lf 11745222795)) (node (lf 103915996995749) (lf 131953073193006) (lf 103915996995749) (lf 103915996995749)) (node (lf 2105569) (lf 1044932979212042248) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 107764488306756) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 119859854393416) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 1080962874132234292) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7449976939) (lf 7231970430594467725324) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 1099008067020685420) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413179532) (lf 8043483061248158040088) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 58829979623499) (lf 1062972117002059788) (lf 58829979623499) (lf 58829979623499)) (node (lf 7852679219) (lf 7453367392674450538516) (lf 7852679219) (lf 7852679219)) (lf 3293533)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 136349643374616) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 127558315442212) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028083) (lf 9002758795676143108132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83572548509830) (lf 963859940656201752) (lf 83572548509830) (lf 83572548509830)) (node (lf 11142328850567594852366) (lf 14630469672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978123) (lf 129757943160940) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 1062977066549215270) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 138550679928886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1099008063799459948) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 1135026965952036954) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 1135024762163740748) (lf 516155) (lf 516155)) (node (lf 13429788191944845590604) (lf 1062977064804384780) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178813))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 10469310492) (lf 352291) (lf 352291)) (node (lf 15101190289) (lf 127558315556914) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 1098979475154960420) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 107212853280796) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 981884780365135912) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 6567707497755597504520) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 1062950679075455026) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 981891932828155950) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685179542) (lf 16107044940) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15906676901) (lf 6051198665889813790732) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 1062977068025610300) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 95667175669776) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 738665112055087112) (lf 1663171) (lf 1663171)) (node (lf 16175194347) (lf 1044926382947483668) (lf 16175194347) (lf 16175194347)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 119857237147676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16309248211) (lf 1004413780731969604) (lf 16309248211) (lf 16309248211)) (node (lf 1693423836756623476) (lf 8707773020082839044132) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85771571798154) (lf 107214597963816) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325524299827) (lf 1080981565829988392) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 6272640657369000624136) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 945853784457363506) (lf 1056863) (lf 1056863))) (node (node (lf 10537312389) (lf 107214598111286) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 6936723446222775697420) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 1099005865715728454) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280076) (lf 981863889644388368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 765688908842614796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194349) (lf 909828289731313684) (lf 16175194349) (lf 16175194349)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 13355835527) (lf 13355835527)) (node (lf 162730472669192) (lf 1134992876326453276) (lf 162730472669192) (lf 162730472669192)) (node (lf 12618104422856248573974) (lf 122609103241290) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185273) (lf 7231925408891845099558) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 13087653934) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573477) (lf 102266661453876) (lf 134702322573477) (lf 134702322573477)) (node (lf 942181) (lf 891813890416492552) (lf 942181) (lf 942181)) (node (lf 1153058960071049438) (lf 909835988728627270) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 7896026202252887867526) (lf 113262784528460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504349) (lf 102259682246714) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040960235) (lf 9002857861673805905932) (lf 16040960235) (lf 16040960235)) (lf 3506479)) (node (node (lf 221207) (lf 10200875032) (lf 221207) (lf 221207)) (node (lf 99740291179273090748661770) (lf 882786897200971796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 9002893894868871446548) (lf 16577896691) (lf 16577896691)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 8855274908481676066840) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 91265841201190) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 828760198977306660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885787659) (lf 1116982327987077144) (lf 2885787659) (lf 2885787659)) (node (lf 16040452267) (lf 16912449576) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 6051162634893771505672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019261) (lf 1098979475557613610) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5570453523) (lf 15033983072) (lf 5570453523) (lf 5570453523)) (node (lf 11437512784544503578646) (lf 622664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852630117) (lf 7748542312855034740744) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 8707746011679214305340) (lf 3260675) (lf 3260675))) (node (node (lf 10805780617) (lf 1135043458626453624) (lf 10805780617) (lf 10805780617)) (node (lf 1548449) (lf 1135030259721961548) (lf 1548449) (lf 1548449)) (node (lf 1135039063399416036) (lf 828752501322055700) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 963856087935942684) (lf 1400995) (lf 1400995)) (node (lf 15034073232) (lf 15571083448) (lf 15034073232) (lf 15034073232)) (node (lf 7986667575) (lf 1044938478649311268) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143965709) (lf 981870486713819164) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878470707) (lf 123151745351720) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057741) (lf 7748299118475156291592) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719037) (lf 846774592655032370) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182836929063844724740) (lf 1135014320159031342) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614297269) (lf 136353267253326) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003074085041038983332) (lf 7231790286609372577804) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 909834883042984004) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 9664299024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940561512800755778) (lf 101164197339144) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943823) (lf 828760197903564820) (lf 16040943823) (lf 16040943823)) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 138548935098396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728661) (lf 127556502937668) (lf 1728661) (lf 1728661)) (node (lf 206716776947828) (lf 9002956954059747770404) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 3154255887) (lf 13086818344) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 1135030259721961512) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827031) (lf 828755799051681800) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 1062977067354521650) (lf 974943) (lf 974943))) (node (node (lf 3691192343) (lf 107214866546746) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 927837185985019950) (lf 103916399583387) (lf 103916399583387)) (node (lf 136905372803301) (lf 846777894411141132) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 1062960569982353482) (lf 3309861) (lf 3309861))) (node (node (lf 88521223348365) (lf 8855401004873196158992) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 909804096918732812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177961) (lf 1098979474081218580) (lf 16175177961) (lf 16175177961)) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 107212584583192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 9298122869240100470812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798001593970114710) (lf 1062972121162809418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 891813892429758502) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 13087719478) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702859493557) (lf 117659824472116) (lf 134702859493557) (lf 134702859493557)) (node (lf 1892581) (lf 127555697967112) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 1098987173078532166) (lf 8658034801) (lf 8658034801))) (node (node (lf 1261025489527685140) (lf 136352529055820) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1423171021246464028) (lf 131948912148552) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 16040943819) (lf 8707745985290935238668) (lf 16040943819) (lf 16040943819)) (lf 3309875)) (node (node (lf 86441664369572614215221262) (lf 1080947480969150488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 81370236551188) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 909808494763917332) (lf 16577880243) (lf 16577880243)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 1134990677303197720) (lf 15100813469) (lf 15100813469)) (node (lf 13893198023) (lf 882798991828877354) (lf 13893198023) (lf 13893198023)) (node (lf 136905641205941) (lf 801730899799851044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9597722763) (lf 10469269532) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 819754091852234792) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407790235) (lf 6936606350433440595976) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 8707746001783609655338) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 15033172040) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564517) (lf 945830694713180168) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1044946176841433148) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 702640709391581200) (lf 1269787) (lf 1269787)) (node (lf 140750106329248) (lf 8265123242996786741326) (lf 140750106329248) (lf 140750106329248)) (node (lf 138554371817700) (lf 7453223277486374420500) (lf 138554371817700) (lf 138554371817700)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 95667980976156) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 891816086688284732) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1044942876695887908) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797112474236461066) (lf 1116999920441557020) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 6863008549520194945170) (lf 113254932774952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12839492374438441861196) (lf 9002677715489687502856) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445872513900345131196) (lf 882803389674061874) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339626131) (lf 107214463926324) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 136353804124246) (lf 16711622837) (lf 16711622837)) (node (lf 6912794663) (lf 828752500785184780) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 1062957271447470148) (lf 3473689) (lf 3473689))) (node (node (lf 51129237069845) (lf 131951059927056) (lf 51129237069845) (lf 51129237069845)) (node (lf 125357547602052) (lf 945830694914506760) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 7453286327881157722132) (lf 1974385) (lf 1974385)) (lf 3457359))) (node (node (node (lf 4764803079) (lf 878301992559493136) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 837755297430192156) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613973) (lf 945864779774967878) (lf 1613973) (lf 1613973)) (node (lf 136905775456441) (lf 1062977066414997540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 117660831105064) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 11677564974) (lf 103916265447603) (lf 103916265447603)) (node (lf 1585320401457348640) (lf 8707628889501600137224) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105591) (lf 1062952878501363772) (lf 2105591) (lf 2105591))) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109979) (lf 1135006070465953844) (lf 138001260109979) (lf 138001260109979)) (node (lf 136355080093924) (lf 101164465750028) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375401) (lf 1062977069502005330) (lf 3375401) (lf 3375401))) (node (node (lf 720662262378037388) (lf 9298167898639304491024) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 180324806475784) (lf 122604942491660) (lf 180324806475784) (lf 180324806475784)) (node (lf 1974505) (lf 846758099980615700) (lf 1974505) (lf 1974505)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 878300893584719896) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 11677319208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950551) (lf 127558315819090) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 846767995585265702) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 1597512) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876131) (lf 846751502910849032) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1098989372101787722) (lf 17249050865) (lf 17249050865))) (node (node (lf 84122774184073) (lf 1008919579315667022) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091067) (lf 1135024762163740744) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 1044946173620207628) (lf 15772246187) (lf 15772246187)) (lf 3473719)) (node (node (lf 1826977) (lf 102264782405656) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 1062930883168428052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 1044950572203655188) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342691))))) (node (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 1826967) (lf 119856968712216) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 90166329573412) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724918087124272316468) (lf 6567788577942053109796) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 684626317392527492) (lf 89620398833688) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049810471) (lf 622632) (lf 61026049810471) (lf 61026049810471)) (node (lf 136354475983000) (lf 129757338239068) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846315739) (lf 1044946175365038118) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715085) (lf 13825761358) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 117659958689846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990891) (lf 7453367386077380771848) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 134152767570012) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416393367) (lf 1135024766928781398) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 981902372551442508) (lf 16980091061) (lf 16980091061)) (node (lf 13429788193594314408036) (lf 127552744816652) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 1843361) (lf 9298167903037351002136) (lf 1843361) (lf 1843361)) (node (lf 16040714383) (lf 1062942977796333610) (lf 16040714383) (lf 16040714383)) (node (lf 16443547829) (lf 101166076362788) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 878300893853155356) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 981883680853491752) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956382669815962) (lf 8707493781512778776584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 882806693980307506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 878304193596047406) (lf 14161436819) (lf 14161436819)) (node (lf 828762948696850582) (lf 14362001484) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15638241445) (lf 1062977064535949320) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 127555966042172) (lf 3375377) (lf 3375377))) (node (node (lf 10537361547) (lf 981863889644093456) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 15571083327) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 6567788569145960087572) (lf 7584210991) (lf 7584210991)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 734170311808974864) (lf 13221568645) (lf 13221568645)) (node (lf 125356406513826) (lf 10469605404) (lf 125356406513826) (lf 125356406513826)) (node (lf 12470512451469747699730) (lf 1062952873400983612) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 7748542328248197529636) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 1597480) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1482805) (lf 1135020364117164072) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1044925282630533128) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 9002902918560800620594) (lf 1056891) (lf 1056891))) (node (node (lf 10268876933) (lf 1080971125033140276) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232299) (lf 136354475212896) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911047) (lf 1044925282898968588) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1044950575559098438) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569869) (lf 79169938063376) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687883271) (lf 1062924286098661384) (lf 56630687883271) (lf 56630687883271)) (node (lf 202318730371180) (lf 846777894948012052) (lf 202318730371180) (lf 202318730371180)) (lf 3227987))) (node (node (node (lf 11208302727) (lf 927848735286345744) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 963856087936237596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426781003847) (lf 1062958370959122502) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 8707628905994274553894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706443) (lf 136352529055784) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995733) (lf 136351119769646) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843361) (lf 8707664918298619166728) (lf 1843361) (lf 1843361)) (node (lf 2056415) (lf 127556503666756) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 131954482479176) (lf 12282159239) (lf 12282159239)) (node (lf 1126003273486385306) (lf 1135006070465986612) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7315742795) (lf 7305757406889440149516) (lf 7315742795) (lf 7315742795)) (lf 3359023)) (node (node (lf 270359) (lf 8264843990133075312664) (lf 270359) (lf 270359)) (node (lf 50032947060747) (lf 738671709124853780) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986896947) (lf 882786896999645204) (lf 7986896947) (lf 7986896947)) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 6509830173) (lf 138548666662936) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 1062939679261450276) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114419) (lf 6936741473815424745508) (lf 16712114419) (lf 16712114419))) (node (node (lf 83572548509828) (lf 963877532842246168) (lf 83572548509828) (lf 83572548509828)) (node (lf 11142328850567594819598) (lf 15033172008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398212635) (lf 134155988795487) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 1099005863568244774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 12482838586) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 9002893888271801679880) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 7453367414664683094076) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 1135030264486920288) (lf 10268876937) (lf 10268876937)) (node (lf 516151) (lf 1008926169741606988) (lf 516151) (lf 516151)) (node (lf 13429788193594314358860) (lf 1099005861823414284) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3326269))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 810733698323644444) (lf 417827) (lf 417827)) (node (lf 16174932113) (lf 107764488331332) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 7231970443788607258660) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 107212853313564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 5100863528) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605901) (lf 828743704423596040) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 1098979476094484530) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29138736029701) (lf 1008913530592428078) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107986125593821334) (lf 16643981388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443547845) (lf 6272559594774731063308) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1099005865044639804) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 98965710602256) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 747672311309844488) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 828755799856988180) (lf 16175194343) (lf 16175194343)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 89619861667856) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 945863680263340100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 9002920925262728740900) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85771370446980) (lf 102265520603176) (lf 85771370446980) (lf 85771370446980)) (node (lf 29140480991253) (lf 1135024762163740712) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 6567788562548890320904) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 1044950574216921138) (lf 1007735) (lf 1007735))) (node (node (lf 12147990677) (lf 981891933365026870) (lf 12147990677) (lf 12147990677)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (node (lf 15503777959) (lf 1044926382410612748) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 1044950575827533898) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 1008885487811264528) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 846753702135431180) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194345) (lf 101165002620948) (lf 16175194345) (lf 16175194345)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 8043708243428550230044) (lf 1400875) (lf 1400875)) (node (lf 14430134471) (lf 127556905590858) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 1044932981225308198) (lf 17249018041) (lf 17249018041))) (node (node (lf 7600842263877932630150) (lf 12080930868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 12080185396) (lf 134702322573461) (lf 134702322573461)) (node (lf 942183) (lf 909828288926007304) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 108863999934534) (lf 8658067577) (lf 8658067577))) (node (node (lf 1253401) (lf 117660831105100) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 1135009369000837178) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846266603) (lf 7453367388276404027404) (lf 16846266603) (lf 16846266603)) (lf 3162419)) (node (node (lf 188431) (lf 810731499300388888) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 891794096455729172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 891794096254402580) (lf 16846332147) (lf 16846332147)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 9150422813661565763608) (lf 10805813401) (lf 10805813401)) (node (lf 43435743043599) (lf 122606687322150) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 6936777502612443775012) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033271307) (lf 1116999920173121560) (lf 5033271307) (lf 5033271307)) (node (lf 11745419407) (lf 810743593928343592) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855819) (lf 6272523563778688778248) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 1044938479051964458) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 13825065032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7315693637) (lf 909801897694150664) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 9002893916859104002108) (lf 3285391) (lf 3285391))) (node (node (lf 12416458905) (lf 83572547584016) (lf 12416458905) (lf 12416458905)) (node (lf 2105533) (lf 8265105228598277226574) (lf 2105533) (lf 2105533)) (node (lf 1135039063399416036) (lf 6936714443421567451156) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 1008892084880736284) (lf 1466531) (lf 1466531)) (node (lf 16107815056) (lf 129754720993375) (lf 16107815056) (lf 16107815056)) (node (lf 16712130803) (lf 9002857874867945439268) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 981891931620196380) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 131948912115752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555702301) (lf 666607517815701512) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653501) (lf 1044938479588835378) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182836931262867980292) (lf 878301994975412276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639129) (lf 138552290541646) (lf 12416639129) (lf 12416639129)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1044946177378304068) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 113259361976336) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 882780300131205128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911055) (lf 6936777493816350752788) (lf 16040911055) (lf 16040911055)) (lf 3359055))) (node (node (node (lf 1105927) (lf 878297594512916496) (lf 1105927) (lf 1105927)) (node (lf 56628540137479) (lf 810733699665920028) (lf 56628540137479) (lf 56628540137479)) (node (lf 16443400389) (lf 127558315704388) (lf 16443400389) (lf 16443400389)) (node (lf 16712130805) (lf 127554355429412) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301739535) (lf 10939367464) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 98967723868206) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827023) (lf 7231889363602151653384) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 1099005864373551154) (lf 909407) (lf 909407))) (node (node (lf 5838675991) (lf 963877535123947578) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 963865983540854830) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117024664621465828) (lf 882806691430170636) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326245) (lf 1062977068965134410) (lf 3326245) (lf 3326245))) (node (node (lf 103914654638221) (lf 9298122862643030704144) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 1004413776973873164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248952557) (lf 7305757411287486660628) (lf 17248952557) (lf 17248952557)) (lf 3359067))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (node (lf 10994736881380117200906) (lf 8265123215508996046876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843415) (lf 115455097012306) (lf 1843415) (lf 1843415)) (node (lf 8389615731) (lf 101166210580518) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224988445433233416) (lf 12483584058) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1925349) (lf 1062950676256882696) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 111063023190090) (lf 8658034785) (lf 8658034785))) (node (node (lf 1261021641035644936) (lf 138551552344140) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1423205656064114716) (lf 136347495530568) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040943787) (lf 891789698207891468) (lf 16040943787) (lf 16040943787)) (lf 3326259)) (node (node (lf 1319067) (lf 95667712540696) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 122605479362580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 1044946174157078548) (lf 16846315731) (lf 16846315731)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (node (lf 10805780625) (lf 7896134288639582126104) (lf 10805780625) (lf 10805780625)) (node (lf 16040714443) (lf 93464864456746) (lf 16040714443) (lf 16040714443)) (node (lf 16712114357) (lf 1044932981091090468) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 98960878764072) (lf 131403384938639) (lf 131403384938639)) (node (lf 1126021967331868874) (lf 7231754255613330292744) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366077) (lf 1044943976610185258) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 16107044936) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 1044950571398348808) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 8707773033276978577468) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 85771570872336) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 8265123247394833252438) (lf 1597507) (lf 1597507)) (node (lf 138554573168868) (lf 738671708923527188) (lf 138554573168868) (lf 138554573168868)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 98966515908636) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 103360469106748) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 8707745998485074772004) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474035109892) (lf 1135014318951071772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273753084066) (lf 117653516156968) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12839366271999406604316) (lf 6567779555349635563528) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153060609606975676) (lf 1044942877635412018) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537312403) (lf 927848737702264884) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 123159932829786) (lf 16711622809) (lf 16711622809)) (node (lf 16040927463) (lf 6936714439023520940044) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 1062977068562481220) (lf 3490073) (lf 3490073))) (node (node (lf 33537051025421) (lf 136349106503696) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 74773166784520) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723052) (lf 7748434233061047418900) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490127))) (node (node (node (lf 2617368583) (lf 837759150552727568) (lf 2617368583) (lf 2617368583)) (node (lf 819750800901554310) (lf 85767007830044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2007189) (lf 108858027245638) (lf 2007189) (lf 2007189)) (node (lf 16712130745) (lf 1099005863434027044) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956875) (lf 119859854393384) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 113261375242286) (lf 101716973740197) (lf 101716973740197)) (node (lf 12987084341976450695200) (lf 828760197098258440) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 1098981675520393276) (lf 2105583) (lf 2105583))) (node (node (lf 12282175639) (lf 13086851144) (lf 12282175639) (lf 12282175639)) (node (lf 138001260044443) (lf 963869282075770932) (lf 138001260044443) (lf 138001260044443)) (node (lf 136355549880550) (lf 127555697999884) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424553) (lf 1099005866521034834) (lf 3424553) (lf 3424553))) (node (node (lf 846764701413228692) (lf 702645107438092312) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 180324806459400) (lf 127552744841228) (lf 180324806459400) (lf 180324806459400)) (node (lf 2105585) (lf 1044938477575569428) (lf 2105585) (lf 2105585)) (lf 3178845))) (node (node (node (lf 40133852274697) (lf 878301993096364056) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 12080021544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255833) (lf 1062964968028889170) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 1044938478783528998) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956877) (lf 622627) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460773) (lf 138550545711156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1925351) (lf 1044938476770263048) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 115461069701202) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462613) (lf 1117005970372755534) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399665309) (lf 1008926169741606984) (lf 103916399665309) (lf 103916399665309)) (node (lf 9224444023324234301610) (lf 8707773006888699510796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506487)) (node (node (lf 1269911) (lf 10201137176) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 747687704472633380) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 127553281687572) (lf 2007157) (lf 2007157)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p24797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ea24fc4d3093d0ff61d683fc87ef0eb41fb43f5875a0fd2170c23705c10996119826484c308cc13042678466099a13fc23504fd0af611b82bc858308dc160444f875e113a12fc23304bd0f5e1d583d688eb135423a42c5846e0b1215fc237057d0b0e11b82c2850308d414043d587560f521e8c3ab07a10f4e1d583d287f30eb41fc43fb875a0fea253c4d3094d128e26984a28943134c25044a589a612927b7c3ad1edd0f661d583d8a11714b47f64d7b846a35ea80ac5312029092e118824a83cb08dc0f25089809a1e82843c10f056e407c09b508582ea420e3f7873b90521cea131c54f04c5420601e83b8a0ff04dc81883b8a0fb1404314475f90521d7a3eac7f50fa91dee414877aa0f706a40ed50798c0e0ee483bc79b103941560879054a0eb1cd440e50738a9a151433950718b22164c288506f836219aa14fc6ed053e08221ecc0730a9e0f62836c2370d0a19fc16240e981d2039401443b987420ee2835c01509f60922834c503003a4002833c6830d7d41960cf81ca8e8b083c3fb81cb0f261d12831c21f03354186342836289c71324271505f8a8a157282ec5af0b5a144282dc15f064d41663f788279052209a658ccff194a070465c4c93996241640e281c71925416665b81c1194532c66588c9d038633f2817c533205d415e36e86e30d7541561d0803d026a40c41dc505383ee07fc0cd5051a096085c0ff81dea09f005400e8084a09b15342a486ec856f08bc15b504b842e066a824c68506c93f9e37e8fe6a08f1c041ce50458a5a0922821c221070e0e72820c0d5051d40fe34283669aff06a40f04d7b8afa02b413f4d758dde18043534d71845a025413b4d6f9ade35d46b884011b1135d66b78d7b07fe35d26bdc4051adf35fc6bd840b1add40f602781529e7b101c2018f3ca07700e41dd5039845a026c13b424d846209321ddc51707751c3e20785170ad20e84116809500721c3a3cdc7e90f35092e2998053049540de29886289f573eac09a47358fd21cd2122c04b04890936025824ca06b14a435c8628a0670e8420681c31f6e3f8c818c79d0e6f1e4439b502f80a60922816c40b081a329a815c4ff0a021a3a7b9c54f1ee540a638582270739409e38086c0a04b132437c84e0a02b08c41809014a04714540188fcea043145434f858ca03f1dbc398501da0061bec376466d8756135c26a83d88cbb197433686eca0370a8405380ed07f1406604d82748edf20c43b750179656160c5a45015809e092a809c127089d0c561c78314a02300cc1db4263846601cc14c8262a01f0c647b9500d81460fda805c1ab034e0fda804c4d502ca00a40d282088ecf20e43b350078fda401641a87409f1f3e3c3db50038d0219fc28840d1895a2ca2066c0cd001e0342800c23304c53ffe05183f89ee708cc7b94ffd8a46199c2ac4ffb8d061b027fcc1a109293fde2d385c49feb028c1fd4ff38d0e11342514ff18a4215c42cc47f38fea1fca7f7c5271fdb012c1244feb871e09442d3828f03de0c5a7f4c67d03460d2a345c68b1fcf16b437643bd80a20ef27f2c6170d7d07962fd81270581078e0f181f703c93f562798fd50b193f8e169810f026d0f2e29e806107953f8608280889fbf04240654fdd90021d427edc7cf10721ce27ecc69d082216327ebc79f0f290ed61d083b49fab1ffc41887f89fa71a743044fd1845200dc1214fc180823f027e7c2291f9b0b5c1214fcb87420eea7e4c5690b113f1e06381cf03aa08227e2c58d1f871e5c400c82110013f0608180ca9f7f13f427b827c8ec30b5c34f86088e2f1c5c40d86088e1f09dc3b0870f0f2a0eea7dec64702d60caa7ddc10b011105f604f817c8f5f1ebc41887949f7316f421b41898f5e20c43a7417d802e003c04e8105010e06240be82089f6f146c01e83ba9f6b044409b4fb38a3a0b6c1214fb1841e07d426f874710721faa7d7c3a70bc604442244fad826e3eae3a9873390121cca7d4c7af10621c727d3c1570c5a3e960bc8fa38ca63e8639f87f510593e7e1c781550c5e0c5c7ccc6530ef220e4411466b8d06128a32dc527048d023e05080c6811b023c006808c8b1f196c33586ec8b170eb47cc44eb8b1e13ac2c54f9d822e08240bf81529f37159c202858c9f3315f405683f89f2f0284148827c9f2b054c00f8117020e031a08bc119022e08227c9c5250a563972362c4d70b7210a2361c6c30db61b123d3c7e90f4d3e4636c85c5106e3e3e41c880a9f1b20c43d7479f8e1e1e7a7c5c8310ec105860b082088f931c5c3e447a18a4a3dfa3b9c7170ee51c4638887a09f1308c417b82449f0f149c1244f858de217127c1c5dd0ab53e0611882449eff0ea41de4249846209223acc8310eb11dc63b8876390421d8a7bec23104991cae3f8859f90221caa0b2c16502d200a22cdc59f09ee166a7bdc16702c600a27bcc15d02b600a27bbc6830356128a7bac0d501f53dce039826485c30b8408d82c09ee307e40ff81e09edf069c0d583fa9edb1b8436f83ab075a10a27b5cf6b1df6103c7714f6b8812100c7744f69875a0ea47b48f1f081e3c3a7b4c40908063c527b3c1fb0402078211fc229047d35466a88d3f05a235b2752cea51ece0b3416b8e149ecf38b41648eae9d4b388c75282d11dbd325664a8f67005a00c46964f67992a32ac01b8c92992b00bc01a803b1929) (q (ReplayFast.packedGroup 6 0x454e2a183d6a2a320243a94b5d808e1e825acc5e50c0d295e52b8b5d06e22d621dac03f076a430e861823ea1bf17e486f46a98cf61aa2870c0dd21c1453e0ab86f7229b084c8a5c1750e761fbc271514983661a34251501b8de6406a8a3c0df01c200a28a2c67b0695450e322832ea2830854271513f8c6a056418b513d8972073289dc1570c5a11aa89cc2ad0bfe0c2a89bc51f077144d63f787f1104e203c32986d30b7d1e063c087f6a267405c5a2513182aa18bc18b50b39046067c1b8867b216544be0b58474a25b084c0bc512b8c5a193a583c15502ae2c1a894c155224d3d566b7883d1e6a103c7aa4121824a04841044a79896a12dc2548a78a24f1bdc863c213218d44960d48208a24706a41b350f580fe43d2889c159222542ce3c1834c8ac319f4859455f8abe13d42b0512187ae10a285fc215217e03ea88fc07f02f117ee10785faa23b046c15e501b89be406c35346d98f021b6288dc44f08c544661d783ad0941445e0d481dea22b07bc07d51138c6a0c52888c01902a5443e8878178a19b43343dd474381f61d0c0e5510f8e761d02270c4b909c144363af826aa21702ec884c7250f39441e02187490051441680d84dea207118436151018a62091a7dfcf81048e003c7df50ff81a61c6a87ec7d10fdd1f663ec87eca1f7430c1dc50f98a4e1572868c19f21a143de0d281a7005143461b890d0a1eb05540bc50f3835607823dcc7d90f7140ee040903aa1e3431407d50ef834a04fc0ef50ed89c6420c0bd50eb8dba1b8c36050e98e4a201a22cd06708b2077a873c6ff0d0a1b02872c483011918fe31f86eca1c70f8c870c5ab0831437e2fa86eca1bb086c6bf50db809e3df286cc039017d0f763d683dca1af08342fd85a986e216a286ac7f1101e3fda869c19f21a319ec1a650cf8ae609ea0b0c4d502c143363e8846ca19701fc07d45c3a132170a864c21500fe431e271908302f1431639d8728a1871d5c3ce50c180fe03f485fc72b09c542f6102819aa17719f41f18494a1733dec1964fb381ba106a319c68d094d16a633d819f071a12e4379820f09921fac3f68783200a206c1a6834b0396073435486a71f6602542b485e5021e02d42c487ff1f161dbc2798275056e18cc2d4874ca16f057c19550b580920322859c1a3092942c60af832ca15f019c80050ad83320232855c15702f142a62968246a14f06ac25250a58a9e0f5a851cfdd0b19428610b814503b9171e0d9868d094917062e386cb0b81427e2cf80faa13b148c2ae509b8146033a803d00709bd426684884e2a12f0f041ee50958e920222849c5a50b8942463f98812902b205407d508f8f6e1c9a83cc10b011941062d5828ea07703ec40a85c48e87167c3a150338f921e6280dc81b0fd9406639580faa0231d343f5474980c6019410447198e321d227fcc5210ab13f9e0fa87fa9fcb03e42e188158e5e20527f1c01701093f6628d90789fa719e44144fcf81ae03ea7e3c0451f0117ee37984b909bd049e09385fb05853ece35385150d513e560248f949f6301247e34f9789923ec279ec3ad2035210628a8fd28ec314743b0483f8a2a3f6241ec4091e7920ee207903a90731a047f34837872241021ddc3a1077520d61d09010906700f481948318ad64062414c4cb1ff1208601d8fb2902314747e747f5807a3f8a3f4c0411fc11efe37d8fe48f2708d47cb428d87220a3213bc22d04ed09d6116827487e30e941f84317871e0c5a12dc22b04b509661158258851f0e4414743ed874a0fb2145c391051509061148240848708a412142b9845e0ae21dbc3a1076d111e1d3844687930e8c1e443cd87460f32221c3a7088511161d38444892b132c24a4419899e10623a3c7930e8d1e2e3c9878a8f031e4c3c0472f8f261cba0fac7f503e91e463fa87be8e5b1fd4396473f8fea1cfa005c79100151e3e3c8878e8eaf1e443ab47258f221c923bbc7910eed1c663f487188fcb1fa43f247238fd21c8a3e5c7e90f95203e408880e8f7b20443de476b90221daa3e8c8290fa11eb641487ac903720d441947d9906a1f623c2c8350f091d3641c874c8e3720e438d47d790721f5a3e7c8390f9d1ede41c87b68f0720e43c1477990721de2404c80910351f8e40487e28fc320843f047b190421ec238fc8210e3d13ce41884f28e1b20c438647c390621f0a36cc8410db11ff641d86d88ff720fc36c47f9907a1b623a6c8370db113ce3fc84f28e971ff427947498ff613ca0fac74b03e91d1e3a681f48e831d240fa471b8e8e07d2005c71b00151c6638c800a8e2b1c5400547138e26002a386c70d0015138610784c909c21fb441a8741033e072c419867b0d4e1fac41c878305a60d2a7e6c2290a2a3f321a5c38d06950d361c6834c8927132c249446b899a11aa236c4cd08d9106e267841a87d70e941f543ef874a0fba1f4c3a507d111261d3844889bf132426f44db8992136a26ec4c909b941be269906e8cd7134c33550438676410a807c54f201d09161188244a04b085481250398ad640e2805c3ad201540361d6900ca02717ec8094ff5875a3fd27dbc3a11f6d3f4628c8fd09fd30e347f4465b8462196a7ffc3ad1ffd0f2e1d183ca877b0ea41de4ff389a63fca846c04d1efd3e4e2998f929f13013c7c442478462091a214c4d7085109e611a827884fb08d413e427b846a) (ReplayFast.packedGroup 6 0x303290ec4010ace1f1c3e487b10f320fbc00083baa42b278c80a8bfa984b278c5fd919d18ae320c9098c7d082a31c424580090a2e10042b3803f07761e543cb8f8d0f8620041f791c5013630b461285f102360b0c1a78c450d4616324f1d19d18ae320c9098c7d082a31c424580090802159c4f1803d02220eec3ca879d1f1a1f0c39b83ef238a11240988135013630b42f081c5058e3094622834f057e0cdc61a52139906002420a8c71233a315c20084d509a60ebc8098c2d08aa2fec01e810f07761e7439b8131026a070c16382d3059e2f846489223181946762288c7d08b6324420a8c710012160437386e109a6320c35d840509161a745c8515d8ace101424583e88e43135426b91fc80131c84004845b18ad0026390800917c2323420a8c7108a6117c63e8bfb1906044401e83ff091646747e584ed0a3e112460687cd22ba1cdc1638134a33b1c842298c7d082a31c4641848b08be2fec01e811113c6121464687950f3a1f0c39b8449026a04c42f082c7038a40d462247218e42320a38bc7170f313e4e27a919c8e4300245f08c8d0e42315c5b0c52b21191c8620a8c7113c60ec41ff92150e411cce5b18a59095a2d82390cc57192213542698bfb08c600f47db83af20261e746168737021e0b4c09a400980121c842298c7c8e43116c22f8c83082a31c424589e30162080c8508c570072025c1d2921309aa134c26b8bfb0386044445a8a6f0262298439883c10e1a319402b83d280130024641405388063f2a004cc91082a31c404b84071f2648745fd81c3017e1c8439287230e661e743aa81310012014a90ec9e3242b064461a4f93806a00e490e8bfa80a710546388407006a070c7db81391042315c1638c0d1f26014c7be4415882a31f426a84d309ae0fdc1fa801f23b3141c2274a27a3b21e7220ac4d309ae10548068be0940f0d0c1c5441593c610545fd9201140e311464686e70dc2051464186c10d46071c52a4a238822320a50ec4d309ae02b42be83fc940f0e4c61a44678be20b0a20ac415082f480464644158252105420b8c5708b632442c080b10dce1b840fe82031906077435d84110d3a29b220bc03502220e9c90a883a882b070c64140db88d2119c20b84151fcd036606c80db0e19278e26884d31906278c5038a23143a289a503ca071905488e298824c940f134450384ab1411488626a84d32409487e26a84d309ae0f441e984ff002e0ff24f1c9e3190613444f08a07095a2822503c4d3140d430e01f90c31f95278e1c489e2a43b117462b49e7881a3f2a4f1c9e30dce1b8422f86be93cb0cbc1a049e3988a320c26881fd0406134c5fd81df038a279c4f189e4a41f189435f5075a0ea18224f1c4a913c528762548a1c8cdb134c26b900d07ea0fdc9008be10ac613fc00b8c8d0cda31941d18517241e3f1441d521ba40a118a90cc20f2416137a90bc03f007a30347c48bfaa42b40c40985213a41a484490984d5164d484e9098c710bb23234204810917c1484e26984d707ea0fdc90784f7001e3dfc62b521189ae134421a520f89a6135c806920117c2103c646520d89a2135c219520ba1221712904c3d307a2481e00684f51efd40f608d903ca40b0ebc809520385b6090286dc52d05fa436a900c4d309ae47fe2b883f4a3fb01a41e946ab8de61aaa8fdc68d03660d9a8fcc567235b145c8d645e98bd219ec15c50a580e642921c0c3812091407e80f82b8a3ef130c25f8699218d09660308258a3eb19c42ae51a98bb2166a656c097080e46a2655ccad05a20b4c6554cad995a0b6c65f51f389e211228f8cfad1fa147be7da844923db1f0c39847cba38a1f2c3ba51eb8d06127a8f4c5730b31479e2ec8598a3cb0b540e08fad0485478e2b883f8a3c313fc80051df8afa0fea7dcc56708120fb48ee8fb90b11477604b84090175065e0cb818704110fb604b856707d9476e34286bc87db10241f651d98e6e04d27d5cfab1fa1475e20783b6a3ab191c89751d389ee13d420e83d523a3005c1fc51cf806e00c464f51cd85721fd41b88608a397147c01f8242a393208c32951c7821203328e2c1150bd611228c3d1870ff5470e20085670b191dde00382b88e970ae43bb874a8f1b0ae43b7878ca383102c1dd405f8456026402f800aa37f122c22451bd836e033a8ddc41d086d46e627c8f7ca36f004400f80caa36b005c06551b3836e03328d8c011235f007c06451ad9f963f0c2c451ab8ad220fa8d4c48b07dd14ce2998feca34f019c8ca51a58d463f728d1c5d31fe146863328556a33f1e541dc40b381661c328cec4ff0b39466e00682488fa71dec3a047bd8f7a1f4a8ccc4f509fe16628cbc105232b010c0c78086a3273e840ba51918c3e19ca8c7c5070c5143ee01f90fb048146362be80ad0501462e2b583eca31313fc1fc5187899e03740fa4fb9882603c47dc518588921f2c3aa51838ae23fd27eec51904863f747cd51818a4a0ef28bfc017019145f67e5879d0eae090a8bdc0970eaa1c8c05f5179883a162a8bbc06907ad45d604d856b07dd45ce04b80bea2e317542af516f8a5e459a8b6c105010d45ae0858086a2d315c42ca5167808e3dfa8b2d1570175458e2988248a2c309ec13c84f7001e09228afc5f1057d4576296824ca2b7025405f5159868a35c62b48d70a2af1c7c3a85155814209e289bc03f226d))) (q (ReplayFast.packedGroup 6 0xe0c360472b8e5603d212cc53d04b13e667cc913ea4c71de418b52619ade20f47ab924f9e6e102c7a94cbd8246493a655c0370002455c11f43ef8ce2157a0c4c239195632f41678ce882f706241f7417782f6079c0bb525f83da072a92ec2db229d138637984e09c8b01bc1324e1b8abe0cfc0464d9b9c8a366c1698e1aa4b71bdc06c4e3f83660da205ec0bd1c9a38fc1ff8e58a4b301cc800524980de49227d1c62f1f4643d292bccab19954956300912aa4a706cc0d5838aa4a301c423983d6a49f0d44161524d8dde1804327524b8dee46be10984e2a2ff00348bf47a7809246ba3adcfc307750f2e3ad87a70795492618f8264a48f027c0e980ce9fc7003c7f1524587ba1eea3d5c3c1212e11b43e787aaa48711448ea524195122a141e08a8aa47f2bfc2c18af0a47b0f04236523b82360b0291cc11702a5404624084388cfb19f480851af83b246bc0a952378242113a06cc0d909c503063178652817b02f471d84051c7102f6200840b1c9100060608001017948d682c84e28b7f16fc3299233904e2032918c0a1019548be0ab90c6a45b179408782b8800f04dc00380bea457043c15b5229802e09f2913c0a904f91d2e1d3874aa3e300dc8f84fab806e3eaa876c21321d9430610890c08c07145430151f9880247e289ec20f227943d610890f489c30dbc27051bf824646fa447c20f111d489601b823e80a700e402949e78072279a8e1c5172385438e06e90e2a177068c85d52178a3e485a897c647225d473e01f91cea43f0874879483b874220ea418c22d1061208611488209f0f01147c350438e02410a7bbc4d31eed485e01f83b6a29f147c8a74275812a15a413a52158a46199482f45418a7e150437643158c5e0c52909c1ab094544b6041912ca4231ba437285fd20b947de28184fb0aad47ce03883d2a3cb07fc0fc81dc9d8f01b41044df3843203841044dbb9b760b441678df29b7736ec16d8ec6a38b471476b82db1b85471616882cf1c093a161ed8e84a37f080c8ced0df058545f626b80e3041145b611983ab0a9e400a897c453225d223e25684de911b22344478510a2c71f843e34f0f9e1e102c2008f1a9e1f3c442028f0ea2b716d4288514f807e45f2884c0a104fd434e36f86e50d75404e10d839c9ef33de40cd4fe1841e072a7d6c6f72255124e01d82db09250ade2f282b6995b04448df4c918f86111a646c2e30581320e2f88628848300ec7d682408a6314c417f824698fb44ac638c7cf1045319629882f9048d315e020806722d9311602080671fc130d61a7838a985b122c8f98cac984b14c41244bc585b22f12606c10b24212fee01d91e497c3076485a4249808a09225e2c1c50d42124a5d3d15104812da600b80ce94e30c6415f4a6f8d22166a533c0a11fbd2996084808e94c3012c8b14a5f829e03323a5c1150bd61d2a301c69d0c05288e1d091ab1f8620ea4f1c01f02a522d608d81528fbb3f2c88480be8e8708343a147db809e0bf47c0478b8ae609fa3a0c0d7217d1c8608d82c28d33013c7c043d9982e0f64630402da2b644241dd4009805a002426884d502de121c3348c348cdb134c26b900c898f193441387f88927178c83a8fb4805b00b4249805f17c1124e2498c71080e320a249d20114463232016c02d00bf134426b8109086900b602f8c57005a1c846328be109aa07f410184d309ae114422e8c8318fa2fec0ee81c3092631c42458a6f14e20f04530449389a6135c1fa84f722cd00b602f8c57005a31c46418be103fa080c22e8bfb03ba070c26a84d714ca299c90f8a5f07823192016cbe1178a00b402f8c57192200240fe820309a60e9404b8c8308a2117463e8bfb03ba178c2458111038622d4530844900f2105e3e4871480bf017c90b8c3485df04a423141bd84261bdc26f80d9a0b2194a02fcc9100be178c06c851b1f961e6440482ef037a1822177c2ef1922017c06c86011906122c3368c7085df324402f85e301b2146c7e587991012180c0decc8309161a7420b8c7080bf0364648851b1f961e6440487950ede1e740048ba709aa131c2698c7d075e404c616805f08aa2fea02fc5e50e6e146c1d082d30fea043c3048607041606842f482b9056e12cc249837102aa1f6c3ee877b0f161d1c898805f21a50366648851b1f961e64404879d0e6e1e543b783a100122e9c26a84d305de31f41d79013185a08bc2f28c8308aa2fec16987f5021e181c10581bd056e036425c860881b3134426a84c709a6135c5cf8b9d02b244ec06c87d10e810bbe1778c82882b055c10986f3210a137a177c0091922146c7e587991012178c3ca87c3088611240888bfb021a055c8e28c2d0fc605bc1778077008610541638153036e47da20ac00909a2134c30486070d321a8462282e716d2084c7d342ef8a363f2c3ca87c30bc611240888bfb238a30b422187991012002426884d305de182430386a1188a0b9c8a78b6885df2f1428d8fcb0f2a1f0c2f1844902220434004844302ae1e643f182ef0d320b1c5fd800902de134426a84d309ae453425f8b7f036e0f6c0a98c65001a0f4a177c7e31012146c25e914f0c05002620a8c710012159c8ce8c570802320c9098c7d091648741778c910bc61124003800307de1ebc1dd42efa42631f4641841518e2122c8ce8c57001248748e28c2d13c62fec1779215184a) (q (ReplayFast.packedGroup 6 0x444222535387d64d467c687dea1fb4a0c87e846c8273037409c534f8c7a1bb29a6c21100fa3e9a8efc0ad23bd153e039854ea69718ec3395347802600840654e43a68e0b6c1688db8942311740ee49ef9c86331a4d1c9a300fe27ba4e1ca1100fa270a2a7c54f07a92666041808113314d265918aef0c022c829a3cd9905a63862700c4ff09ee15726f5d0df057d17de7008deb07fe37e22f9c5f70be61bb2120c2db04814d162958f7e8bdf102c8a745ed8bde17b4376504181ba41029a1d32b0da6194a31bc6390c6e14428eec705067a4d02838c70320e218dc30686729f5347747d483eca50b055c9425341870a404a84cd0991fed447e108911ea4e7020c939533f8df2450299ec6fb0d754cee37a91410fde1fc4413880f0c9a1b4c2e250e989d643a4000522385fe488a99ccfb7260e130a99bc51b0fea179483a402d881e00b299ac3d125924cce2a586eca5bb15042ab4ef5a5ba3bd2998c23305414cbe6bd82a0a56b4ad499553238b4e4c8c895532d9eb23d8c2458f5ea6571bd42e241398b56438409c828ea4f7169437a85c5101a204c3e8927aa653057c0cd527b8f2249ea993d30709894c960a281de91f723ec47e8028a64748cc2e2532180d2022298fc57907e94c761c2833b20254c6e30b8672a633185c36152eb8dea4baa2aac6250d85154e2aa8553200504e63c8876c826704e40018132a603150c2ad52198df24862249c51d0925172e2e59300a5fb147c97e503785da40da81ec2eb20793ece2d58fb2889b1a1c22653178d06429a933c64724cd49662a7925881b7133c06d52eda5da4a0a98ac6f709bd14fe29f85250ab54c4e009801b01154c467e5930f897a4c1e3f087969b5b4c1c69f46238ba2188a658d2f11962353c0e08da104d236b2745cd211cae09a474545498a920982986c40307694a8e293855a8c47188c951512995022a3c4f6912915253a367468e5d04d2349a842c21321094c2e04181788c470e1c37286df22b6188c35f4f4d87b63d32984c6f52391462e04d918aa60f38bc2018e309a9f351c1348d4ea60b088c1c39046a60709a473d53018a56456a030c0610e310c66186831906154bfe67a8e2904d239e297ec5171cb94bee28c851f1e7d4be62a49000a5ef152414c9000a41f0e1c90752f58bca1822979c5e30c114bc667f8e3504d239fa732c5210ab5384e70982691cc94bbe01e8fd8a5db1be49055299a532121a2e1c6f90426170a975d20b25054ba628e81c309254b9e9408d79a12217023b5c3db1af10a2e18b876b0515412630c8672835f41840d79048a46b14a46414f558dee48d47d64427884e03ba6b7c31503da0d2a41ecd6f1eaa20f4208840d1e714b9609391d484b7018412d4fa182ae3e8489552e3829e078a970c12902e91df62c186a88ed71dac3be472b8e56137a96fc6f70c5a036296eccf907b63baa0a1c14320954ade15d92b706c949be030926ea5b7010404352d9842a496a96bc3cf00e9430637b90c094bb0dbc52e4655806e195296ac3ff24eb10346be46eb8dd6047c93a52d39bfe395c1678ed0a5a33c246af840f1dcd4b3e2018deaa59b17c416040e181c201d2965c01f05854b262a383d0a58f3d5c1ff8f3ea58b12ec2598b8ea58734847a483db1e7540de2f89036a583027c04e8208a57f01b41ea527b8c5a0f0493d846ca57b15dc13e52bb855e444a95cc0a904114ade0ff832a96d300345b4513d8dde12d426f467d899219f444750078972401c89e52b5a4661942959c8fd11f614424fec2af13f94ac628085070b754abe1d783ab23aa2432956c32b0652059c80041af835e09f292fc6f3025a12e492f4b07960e3e5a6bac6ef1ae94aae09481c89aeb083c6ba5083a106137a954c04902a54a9e2b68596a54b06a41bf82bb06c94a8e31290d2a54308cc11b8328a52f41643284d7586e635d292fc20b09be1fbc3f6873b200a497c0ba4d75897218046ba84dea2b715b42cc45b78b6e456a934c211252d43d6317926921e9033e00a8023019d11362269212a3934724947529f875e0eac48691d511e94a7643b88790a21247648d891d0a21245648989150a21390e72183db1c79472631687cf2391195628c823e8ca319543648650a25b18b432950e38de612d426d4d758fde1fb4413881b0c9e1b3c6ba50cd814a09f23dcd0bb0f72438a7f0c19f1fc118d60aa912c82b303740ac83c10c6a4332742ce851d054a6e0aa86f3218d4a662288474a52f01fc7ed4825904a193a8c9d1930c9d4a5637b84e2a52702d45225257803e00640775085a10a1372882c16b065d1aae10586ef0972441435547458e8a137a8e2c3390ce536ee8e28dbb2526397a0c4c18924ad4a4e16982db1c3d4a461be8387058544fe1c786350db244fa866d0cd08353f6e0ab928f1fb605e22dfc6f50b7d4a3e0ab9286a51b0aec1c0528b83fe0cba944c15506294a1e1e092858c5a11b2412c81b10494a0e37c84e2a5031be426d4dbba38a36826cdcdbb1b3549fe1f18b1aa4fb1dec18b527b83de106a93cc03f1f95045e08b816ca4ef1be42e146278c4e14d293ac12304113e867d08178a4e71be48634f6b9ed635846ab84011ab149c6351869f1e0d3de627e84fb1ef149be29e83cca4db10041dd526b88ba11446ff81111eb549a67d0864ea4cf05ac1964f4b9a4e3cfc1ed8f4aa4cb) (ReplayFast.packedGroup 6 0xeb48c2c5b1085146060d59118a2af008c00a843101951b1607686c4a0e7119c09381230cd5081e19c863d06560ca4103816725ee1bb27f4c63d065241cc95641cb833e083c37b888f0fde1fac3f688270f0640147f481cb05a644aa09ec1a5027a077a710c21b070a077a6d2c2172249364e294859885970b2c16b8c2a85970b2c6d282cd1b250b2e16582d91c41442e20e91e28a970cb42a5864722ed44169228fb2a1f70cdc82d40d98c5e036284cc20f095a1d127fec6fb2635390e24b84628e27390c389456d8ada15bc3764e3d89ee463a30ad2fb25fa38f2306c60d0c2a1442072c0e50156082231dc63b0c8e0d027d5c70123b53b3613e82790af60d92764c83b0072442a761cda10596387a75ec03d076d1dde1a2877704ed3aee28f90fa87bb4a0c1ee87ee9c8b1be484c4e41842a4a526f6c15f1c89265e6f68e411342020c4cb4e41810201fc4f64ded950a26cc03e89fe9bc7191c88247138e2639026e2c221265136de94989b29adf10748f940b3881e02cc2088ebc8afb02b42be827c9913029c21083f6990f140427c855698c317742af40b38166104422e8dc098a7474c20e8f7f001a003c8c483d4816710442048c53001e02cc6308f7e98db005c0078fba81671044059845b1da502ce20880b3190e149476840b3882201748178e1d016631b2629c45118a610447664c539912314c02e902f0822116c76980b31c39314e2088ec318a613dc7bf800d0822102427f83d5083a3b22671c41d07a932262088c5309ee321e8b38ce298f3177421d4c538822314c636c4511d99314e21e811108b640bc6294c619d92474c76140b382220e9c01a822905b620848f880b30e9d314e20484111d9238747698ecd07f6178c41084892309310616d8faa98670b4416b82db1b6d30ae61582cf05aa3aea615cde3059237123e9c1550fa64a220e6c19f06e20732610c70526fd0ade9728fbc84af1dbc11585e5021e13cc3868257056d18fe8de87f489ab135431f47d9a1be0b123c9c351058907a60888bfb05aa13b48f740fd852247843c940f781ee07a407e4747871e05543a3449589be1f6424a4c178d0a409a3bec6f10ef93036130825f09fe48a2604c36f1add2fde382938497bb06ac98b81df26de07825e0c279014a4ae250ec33124cd2506377888984a23e7a443c889110e00a241ac93b15fa24fc94789408e6f15c41fd4117822e0822389c2391c863b041678dec8cdb145c28d8f64816f00dc1219157016d181e28284fd0ab1115e28484fb0b290f6627a83d6876b13fc27b8556860308d499842fd806a070405f41598b56056206cc6f704a2030406c882303ce498a05dc5690b19002605d8008845b08b404a870c817702ec604865b076a314c05d8c0908ae181c6368a1d0cda30845ee80952402321c2078517107615a41ec879717ee200418082fd0b1a322434f8c408c0f0ed46298457058e02ec60484d109aa1c4c5ee809708060f645fb83011912146c9c680530f322024303864b0292121a1ecc2c7074202ec604922107b232247db879d0e6e04dc0e08c4105e230ca1ecd221058e02ec60482ed05fe30ac620822f038204dc398870d07b23e1c5e0471381763fbc60444578176302429383b518a600e47f68bdc80c308ac03043b5817640bc60440bb80be02ec6068bc081772f741da8c89017631b4004845718a6149426984d707ee11860078f7e88af287461080950a3a00dc630845708c2103c9008c8688c3442c41a445789ae0024268846081770ed4644851d17ba00dc26884d7012e115c0048269182e15143898c5318c2100c41a879d0e4a118405d47138a4a3e0a22bc097074a0f6401b8229047e115c3a78c530e1a48845fb91810011118607892f2876b0f641da44578a3e318498643d989aa135c02d805d07b10ed65ee83b508c231b4201845688c34804643840f08af116c62943b597ba1c4c6368a1d184202541da8c5308ae31e41d384608e272f741d28097076a314c230c71324421182389c0370452134426b87130e3e02ec07892f300110ed628f8c61076a00241348c17186615142ee8ffca5e7177421c4c6189aa135c1ed800903623182230c46117ed2e9e28e8ba725e54e3e29085d50b2d4886088810f24414e362f285e3244330ac9108c78a71714ac8b4524d854a10da6b7c2af0c5e19ec6b78823249935be3bc87831add4e2625c820f2035186e0d5821d03bd183e30d860f0a2106c62a183d0835b06c40d6536380824d8a9c3c5290b294e1619c9012a7070cc4814538183661a341b2537f867e08841ce5377875a14a49bb41ad835a00a2253c201094d18ce0d986328d0f1a1c3448510a6fb112c5c7537b8a3a1a8416b92f29f4b146c4f346d581061b540f581f10d9a3e929bcc29124b14dde2b88510a6eb1734376456b899e132c04d856b07e14dce2e39108a6a34d749a8935ea6e311745fa4c3ba04630ea9b0d3610e9d4dbe051936d8092032a9b5c0a301954d6e26784cb26b54da65ec845517914d9e14182aaa3db47b47da53658bc6132c2668442a2c7132c26685e326be458c221535f899613249af53618bc6132c2669360a6c7028c01453618f86110a819c4cb099a178c81983baa6bf1a7425e5033a066110a9aec4cf0996159c1f4535b812e0faa9acc1c326aa458c25f5357838612fa9aac4cb099a)))) (q (q (ReplayFast.packedGroup 6 0x33e0678904822b0eb41d792f6819f06dc06740db8a1a13ec28485031229033e27d850907520eb42ce80cf107903261d483ad075e032449080db022a06ec3198463025205c40fb41bb920a045449080db019212e4379820f09be1fb480281bb0252072447c41bb8bf612e4379820f09be1fb440d87eb0f6e07341b592fb11f223b40dd90070d521df442a8409123210bc8708908839b12e4379820f09be1fb440d90050fde1dec0e6895d050241ac18642818bf6249c198894b11a2094489841cd86e2073435485811ed107de25c86f3041e137c3f7873b07560ebc0ba841502aa0bb20e4c37120c905c628684fb0a12140c48e86f30972068410785fb0cf205c40ddc20f09be1fdc26488ed072203547cb874702ae4a7a0b8c17110aa0aa448c41718de6137c3f984c911da0e442d381f70ff5045649080db0192009c00e8023002a221c25c86f3041e137c3f6900507520eb41d781151092478c05a88830c6622440d092ab08c504561078115111646f4217887b1126169c095c58324ed045625c86f3041e137c3f6881b200a1fac3eb87b7075a0ebc76088910c66220c1b881cd0d521df4204889321c20a9c43d40db90f24ae406d873b0fde492a06dc0c907560ebc06d91d509b2121a06dc21307520ebc2318129029e05d40aa88a8819303244ca88990bfe045441680da822b1fcc92540db8dee0eac1d7864f1f5a18bc4a940c98bf6036c08a84d9075a0ebc0e4849f131e0ebc1d6849f0de617fc264812b06d6032436e87090376225c448887310f6224c33c888f06e20e442d387eb0e9a18b4317817110fd06ee379850d09f61424281891d04264a5c26f417187560ebc8ea8331256e255a064c8a30bfe04ac43c836b0de60dc40dd8281209e03240b88851119203541c88f9682e3413c064821309be1fbc39d817110ae01f40bc428180461424111839d04fa23e4171836282e30e4410984df0fde209c2ff904f01923e5c06a865110dd03260948023002a05c40648c92839313640e49119131e21e428684fb0a12140c48e86f30bfe084c26f87ef104e193c0fbc62d0c5e4a7a0e4c6e50cea1b8c37984c907560eb41d7819d03fe080423a842903ee12e443988bd114a22cc45882130722055c31681c883ef0eac37283ad040210a437183af03fe11d40fb819d0db619d42ff828106d61bcc1ce8331071e143427d85090a06228c94e8925160d07262d5918682570ea41d683af050219d433d86790cee127c4ac898b116e22441bc86ab02563c4478d8f23243a112208ac0db0bfe072408a44958352388208ad18102521bcc28684fb004614242818015253a2444109867909be406c3f6836b1036078c352930d0196241448c842f043224240ef83e3033a125206dc0db029e04520e4d18103910bb64c191d5129d04568c085ff058e244408a84ab05f2373a0e4c4ab096a25c208ac6f30a1a13ec28483a90a060eb494e8911042619e425584df1bce37d46cf87ed229e206c20086a481b717fc26c82c7075e117c06d836b05d207244c78dfb1b82045414086790f9617a2140d3892036084c43941c98de60eac1d683af2232127c0ff86e30cea11d49c4919281b71bcc26c83ab075a0ebc0e48dd91bae2fac6ed8ddd097226244399119093e084c0ce81ff04021b8c33a86e508ea10a445980db1161072637985ff09b20b1c1d483ad2726263c6f38df503920d0c1408873116e084c33c84df0fda206c3528401115d0a061d58def075a37d41d48de7075e37ec37985ff0992083c26f87eb0fda206c14086a50cf22442140cbf3058e1a542b385170802453c6cf82ed1b8208bc3a585390a761d320e4c3a909b2263c6f386f30bfe008c2849037110622ac4ac82130342223c2fd87ed0502401440d8db303921c3c9c25037875a13644c78df50752379c37985ff004614241b88873117a17ec109931505021fb46d9881b068a4e146e08401206e453c6cf53938de60eac1d683af0c66446424f81ff0dc611d49c98371232721cc45e919311654e4e379895d1106255c8c9c62d02ae084c8c95391886610ec9c6c0e308514e1635290398cf619e44ac492f872217ec4974fd387823eca4bec97d237a24ba765c4031e410c0e0a4833b06053b061f18fd29aa73b2c6a984031d811dc610186ec865318f419442b9868a0ae43b8903880a73e343ca80528f6b06a41b043f1803a00547dd400b80161ed41f850c38a3e430a9bfc5fb12514d3646e83c111b524ae2d385a5125646f44b64933a37a24ca12dc53d04b50bfe17f901503c5254e4a991d5130d249648480dd11d923a647488cb1aea239a1c7c38f07222492998c4a90f714c6e2ec8456931f26244c788be8bf70a8c2fd4c3389f614242cc4c2b986630aa986c58312094bf61908264a5f70eb41d781a1033e244431988f8a5ef2244319888292ab0eb41d789550c662592979c1f707394b968de9010a573143427d85090a06247294ace8d1d161a8c9785293854a4042931c21b0712411a4c7c98f095a2632922c72d01f548a637a934ca4430eb41d791ea8bf746f492645a98bf613842d44989a44212cc25c8988a44322e425588b6a403008c00a80caa3df0ea41d6883d0ba635f28f1c0b5039947860ec8462a3b7053c23146a986e21aa28e9c48b1a3d46f62dc83ab075a03b4214518f83fe07e40ef51898756) (q (ReplayFast.packedGroup 6 0x32431284fb0a120e1c15485990d85115e26c8456882b0e341c88926878b0f141778015004e054c453841508af1194243441581920ea41d683af2442250c23185ff1276105442d843123ee24f421684b1127e0f8c7a94415a4d224fc8de842b12460f944a342ef878a032420a887d02ae032420a846505de251449d8457223e216c218842d128e4c2449f44578e721cf439f87cf101e20b441a842b128e1bd49a142ef82ae0ea41d786f704263d548a585ff05dd10561d483af0c4a476a1e2c3c507e3143427d85090a064a721e2c2c70192143401383c504360e2420a81df231e078c0d482c30712498c2fd8023002a0fc422b90ea882b03241e283890046005422f86c3082a115e61982a90195105606482c7078a117c2fd870107121afc342850d004e0b0c37192631ee20fc683489e487cb1bd499143c5878a0f9410588a287cb055c1638015004e054c1d483af02ea1cfc41684630bfe19421e2c12d11450ece105821110990326064892085db0dec3da42678b4e16ac4a3842f127d032606482670a1a13ec3148027075200541d782ed02a6118a176c0230a1217ec13e80c909f600547be850d0c52009c10d82ed07660e7436d912305863a9447843b385da13ec06480230a1217ec13e81b70a1a18a41d9931b0a1a13ec28483a90a0623c448e86011dd63a54786802d1ac50bb61c982ec87670ea41d791e085db460406482ed0a1a13ec31485090a060eb41d788f1123a24443008f251e42122c795437f842644f2016c03900590bb647880230a1217ec13e836b0a1a009c00a837306de228c47c821b0352448c0f083610db61b9c16090130636449407f80ca84cf13ec00a80c91efa1434314848304ce23c41b988a3028a0fc41e283b306d613ec00a8f7d0a1a009c19b85fb05824ae4165841484cf0fc41f285fb0192143427d8629090600547be83c508ae099c27d80151efa0eb41d79069257242c497f86e31196238424f860105d9099e00e850304ce4bfc1bf4457878a13ec00a8f7d0a1a009c00e8503066e064413382c11b76232c20cc39325e10f962fd80c90a1a13ec3148483002a3df40138145078a0fc41d9833705824ae41f28415928a248c46580d9126d0f9627d80151efa36ea1d9c5fb0a1a009c00e85031b8a099c16092ff07650f1627d85030ab90ece6dd88ca86ff226c47488e085db237c44d8679271108962d392ea8393083c96f40c9819213ec28181bb0aba00741d4801507560cec7738ef107b63eec67a41bb804e0074011801511f5033e20984348193032406780da822b1c249a040cf819e06ec0e4811523ee11dc11288bb07520eb422b88af0b064b1c7b04225a3ee08941e2850907520ebc8c0814f08c610541bf85ff270e40e448c83e50766160c1d48f3f05da3d821d9c97512de24ac31684c685db0eb41ff8f56822b033c0dd81c9003a0ea400a83ad23ee021c08a8873115a213403f8d211a1634641ff88ae822b106400e8015010e11dc06781bb039247dc1e283a907560ebc8c0814f022a0f942318415076617fc17684950422218c43592c3095e219224ac3a90756221444988912586131c257892a883311dc0dd80cf03920f141d483af112e22f4437814f04220bb423143c58de21bbc4c842eda3020bb41d583ad083208041e285a10852222c433897912c225fc248c07f1f4d0f168c08115082a0f9417685ff078a12441d984c6892321bc4bf80d512650f168c081150832067420a83e5078a12440f180b10766225c4b4898510de055c03f871b01eb1c9c07a43b3803a005404391f70a1a13ec2848503075a18b4446886912c607de1d981f6892313ec28483a9075a074c2cb883d12ea18b44b74419843a008c00a80cb03b90dfe1bf9116882b0e341c885fb092a249a1f2c4cd0996260a08ac6750cf619e481c92a5022a2594435898b1f46253a1e2d18105da007400a808723ee17fc27d850307560eb43a688231c4206741008fe7078a46f47b68429254e4d041c2833105f2099c327929511cd0f16445815712f10bb600e8015010e47dc26782ed110a25a44b3896310c625940ab86ef0c5a169406b82110cf20f143fd8fe70faa1e4489d849108310f161c8937e85db0bb41d983c1078a0ea41d583af2586122c7a343c590d62244934898a8767143427d85090752140c1d583af111a21a44c1807f23a64b0a176c50d09f6142428183ad039a0f04446886903ef01fc68c41cd87560eb47a241c987560eb421581c9086221344318867230211dc4358865039a21a20e4c42b0a1a009c00e84fb00461424281801507560eb40e48873110a222c23b9181111a224444381cd87820f8c2578f42839303c4215801d073e0ea400a83ab075a0ebc0438477039222c44bc884512c246040a7807f12da25ec2578d171a3a344c65b8d0907ce0f94220843f07860f1401e83b30e31072616383a9075a0ebc0e488ad2302053c4b2846312be0f8c2578f351a2e01f477b8ebb05f239220e4c3a907560eb403f81c9078249a46828d111a260ffc4ba41c988ee0eb44599181130625bc1f184af1a2d06ee067801d075200541d583ad075e22644ca88bf2302053c4c684630bfe11dc4b589870376264c2158431130221c40438977078201fc1f18d10837718b437a864d105a20ac3ea880f251e26048de8ff7126905c606b80d512f9) (ReplayFast.packedGroup 6 0x8dc118833d082910e647788f706da227a189c8ef123e0dbc47b431186920c441898fe6882b187c18243018102020c42342a791d60c0448082a7082a4d1c285802107f213f40098f7f0bb220f220dcd4f194910561538301086d0a9e285830100420fe415381090a1613f42cc801308290c0607685b9060110567bf883c87e313f428591e687c73cac71982d11d690f1623883d6875f021403e8cc2875b181c71a41e9836607a21d5c21d03b90ea6198934086cb1b8c36e837925e60d921cfc3c10f6e1f3c20d86d3247905d631781550e761dec41381752512193c094913885df44b463892848503195c33086ec82fb028c85a4065a32e04140be806500c63ec212ac047011107a611b82350d1a0da20ddc20f096e02d43954027838207a2011c5210b29007678983db19fd005600a80230a1a13ec28485030902245200ac015003a008c47880270bf623b42d3833d23ba4c1445182ef1241009e47e85fb004d034e28d83b881171be48a640158046120428684fb0a12140c00a891480f743c488f401591fa00742de8015087246f4013c01d0df223b442a85a701aa085481d88c6802b007437c82c70b7a008c27d8503002a17ec2ad8f7d20d2231c47685a70b8a042c40992ff0fe60cfc941821310f1007648c808b00f6009c14085fb003a140c1328023002a0aa442e808910ae1254128867119a5022e14088f5002a00740788089004e008c04586690ce234a406980230ce20ea468540d3804e01ec00e82810a0609940118cd30456095412880d31a4e1764972893081a70ebc68f85e3075a346428d80230c960e7c2b384f3102e180c690408b804e005400e80f10112140c27d8f8319e901ee013801d0502005447188cd0552214404488d5004601ec43a833f092901ee0aa911f04221cf42cf80fb1f9e034c8c488da804f008c242801d0502140c13283a907560eb41f8802701160a9c0dd807b098e0f8c7708eed078a174c23488d887c700742818265054e01ec263842f08ad01ee1d483ab1cea0f6c739402787e20074140850304ca008c3348671082a2354442807b12ce0a9c494842f12c2257c140894d04a20ea47478e830502253412880230c96143401383ad075e3a2474385e307c63f644aa82c7055e0b047374415804619c400e82810a0609941d483ab082a10bc1538e85098e236c46688c902b211e446e44c7810621ec128887e88af008c23c934c882b224c04188e287e30fc443a84db11090a06011833905010fc61f8886300fa23521f8c08300fe2142140c28107e2022e4718893003a13ec281801512ce022c2ad808319e90fc6140845700460fc40e69069237a413c1d583af23aa105426384950106136e0408848898f131c44243f1a09e0eac1d791d50a1a13ec2848503040a462420a84c7111a2124445888501020fc2263c495010601f443144958bba33d220ad04f075621d442888d5269a105222bc28108ad11a62008ef288af0eac217801d002a21e495788c71212022c47e808307e1105603f8cec87e30f0467643c587560ece1ed8ef0871f1c0c2ee86728703176421d431581a610a2177c4b924310a06242802284cf1bec82441f78dca1afa0e6c63d065906be1bd901281b71b8c35f40cf9e7635cc2038f3681933c3c78f8f1507fe3ca2043c6f51f45008e95c802308f6033a011c08701b60eac1d780cf23aa008c47a924b0fde209c37b80c080470324910808701b60eac1d780cf23aa1bdc013801d00460054448887f110e12a426d87ef02e3209c06040cf819e2432043c0cf01924884286801d09f614241d48503002a0eb424184771306258c4468171086210ac434808712f201fc4b783e31a2e341c206915723dd05c62848503019e032424184fb0a1a11dc4469221130647dc0b8801d075200541d68087085a04144b7897907c63d4c93a8f3682e30324241847712c647dc910898307520eb40b8842d12de25e41f181cd1a320f6c79b4171875a07dc43440cf82e2099c0d788550dee06bc06481710906488427d80230a1200541408911120a166406784a9121246f48c488ed01a608041c880cb07560ebc85088a3016a4bec7cb8d8108d235da140c3a9075a480441e8904835f06bc0b882678a1a13ec2848503090624520d7c1710192410c37b8171043e18b406492210bf606bc20a82ef0502250c45389391246099c33e42818502228a177c14503390a0647c891103970db425681ca835f1434013850906fa06bc8238337058106761c4810903c505c61f882ef019248841d483af02ae0f143128171116e082c0ce87390a750676064922105de05c445b820b078a055c26687790f9e0a041c7897b237a24b41c8871b033a067c4ac928d0702253c1568314871f055c910928712c90a060648171078a119406984870c4a488427d83ab075a2594947897b085610a48ad90d282e303241e282ef08ae0e3c26383b302ae05c439c817882e30e1c38085fb076618940ab84cd08ca4884013801d00460ea41d78779050222e4497886d034205c438d438f88ae0f1417780c90b561ce424a83b30ef218940ab84cd08ca4884013801d00460ea41d785fb0e020e1c29c828189a2089c81484630d7e0cc4342838f036a0a0408b81a321fd16ae06483c50c4a055c17783a9075e131c1d9853ba5c2118a29cc86d00fa2382263c3c5092b))) (q (q (ReplayFast.packedGroup 6 0x143c00d823109fa0084009905b065221dc1a4808510a6031c3d3807d037618a40c44369804a08cc11b82a704a223cc0108013068e0ca41a48385018d0d2611884fd0466141408192ff055215621a3c39300490c4611b82330666416a182c47b0c910c061538283046e08cc282823506010c0e7098cda86030c9c95681ff0dc60da2165c62f25b10ace1b582ca840f1c1410342b18dea44b2145c2131c890a2634186ba850f048c3c94285806e2042138c3371b8903a600a8283054e03a211ec20f0e8908ee1b9925e8433133489f41bb87120092079c5170b0900964618219004a10bc0dd801b046208cc00985dd01124bc2012c02501e6142c01083f9262e086414282a71202241c48793311226087421885d9268e0a1a10cc219122e0a140dd82a7046e08cc11a88c304a2398c7358349055e23bc20a83030dea246a10cc917004a03cc380828503760a9c11b8231046623cc6f18bf709f60ea4303821904e609c446188431216246c43b88ef0dea39fc71a8eb705de094c030c23d04760acc1588060843323cc23481bb9202142c27e82890b7a166401280f303760864143810903750a260dd80f3046e08d40129061054e008428588f7122e10c42178913120e0fe448093172662243a143c1e303c23dbc881883c8377214c46180f3004a0a2c37e821b17ba0a1414481bb054e094411b82310466246c48784cb03460a1c98e88ef055e381c16a81451b4d0a1e15380d50722006c0098085050e21da0ddc2a701aa0e4411b8233121e23cc26581a31bc613ec48581bb10ed0a2607982850036004c610841517ee021447982a7046e08cc12888ef10ee0abc03e8cce850f08443e98345051106ee0ab821100fa443a0bad24b02ea1fba079c89f037603cc1548287085a241a143c901046e08d4012906111ee0a9c27e850b0b3206fc48784b10f7103ce42980f101e6115a142c237046a009483088f6837f1bfc7fd40f3804a08dc11a9061087206ec10682a701aa03c411b8235004a41841c8801b0466004c9c18415208602141428949119e256c440862f04a201f40aa8317175e1dfc39681f5037e03ca142c0f10036004c0dd80252086021420a9383041a0a9c11b8233033e0a144a888e5112a094403e8289068a333a142c1bb270623cc078801b002600948218085050a0d1414388c305130a9c119823504a201f46664287804a410c28784fd0a16141494e428581e2006c00980850a1e13f42858505253a0a9c06a8391046e1f4c5d8807d00fe234a0ddc1bb12260a14264889f041e08dc11a802520c223dc0cf82a7072208c421c8345068e410c20a887712361bdc143833111e618bc0ba87d305121fe2143c025046e08c418242859226132444f820f046e08d4012906111ee067c0dd82a7072208c411984951c12385c14382850602245c37c831111e6140c1d64301846208cc704801b00260c0447982a909f6214c46183af10ed0c0618082a6892b244c44f820f0466125426382a91cfa00941198505095a243c34190270f7e3fe473f4539895a20a2263c2a70a7208dc1198de312160aa448b86f909f6140c4618877123609a47d344959226227c1078495054e131c29cc30111e5131e11b82331bc6242c27d8503118621dc48d82690dee3e9a24ac0130042031c429889f04663534146c0b512010a2e9b382a683770a9c14582a9113e244c461885301aa1254263876d051a1b2c0dd8900898f230c1548853092a0a9c06a889f041e491224ac237046a0094830850f09fa142c28284c700fa10e4821929c8517230c11b8235004a4184153828304660aac48b82230b4e411c14584391cc611a412888f2851700941539043082a0cc443b891b11e609440aa862f05150c16312830486c710146844313842e4c92180c251118500961538237004a08cc11a801306020aa429d85391186247c12886f106260bb41b1889f0cea1b6c181849511de05bc1b9812d02a636aa189c53b0602247c37882a70a72230c12882a9046e08cc47b867b06060c4c47782af1cd50c0e15388c304a2169c1c88233082a0c0c303891b10ee18bc8988c190db114e62ca853911e5165647982a70a76169c1c882370466378c48f88f712161bc433d84cd0a06246c31687f9104e44b2281c2370466140a234c4fd0a0a08d474b84691d2114ee18082a9122d14e611b8233046a0d8c1b086e3251514360fc839c8a13086c879450386720ca227dc237046643ea263c231046608d473182691c1d1256153850f046e08c427e850b0466141448f929d04423084181839d123618a447783370c0223cc1288e711d020b2470643018a1e13f42858505123e125418088c301024aca180c0130036022427e8505109e21841808c21060615742638418892b1254489891f0de60a9c42980d5217d136e37984e2892b247c24a845788ae136c20c88c289b70a9c14185dd0555125624a84db11860a9c8148237046608d447b889f06c60d841b986e303fe23bc1978415067623cc48d894110ed136e1b8889e892b230c153870b072208dc00d8233046a004c17693470626487c9c1931d082a021447b8853121e23cc43b891b01aa132c0d1825100fa084424a87d2898f08dc11a885906de0dcc42f82ed109512561a28ccc88d30ce42ac44578036004c0444419846208cc20c92fe860708dc1188302882b) (ReplayFast.packedGroup 6 0x219c6e9487b8df61a5243cc66104c921de31b86610c820992321c3210c6d135626a864300c1143625a850c90bf139c23b885e8be717cc2314015802a0eba43ac4ff10c921ce6b08d59080a3572438d2cf1bf121be69a8d3b080234da436c36907a921ae6f48cb907b637c2320c6450c820182434c5790c6d219e1678eac90cb141c324486389ee4422331c6f50dee2e0232cc6590cc618da430c01f02d9217e104811702da0484231435586aa082242ec65f0cde18da42dc41d2015216683a813690af3a6c74f83db19b521561538672831b06040c68208803b007478c46198c321b8c13348538c7a19ca428c54d25f9186630c86fb0d7907ee10081fb03bd213e37186db0ce52136026923084830444120484b9dbe0b6c6e348498a56459a0f4c2a703d1211e35985ec908b14ac2cc4843805e2f120c9c47307a5060e0c981830d5506160c281950411041e35580ca81ff041c07f82089073351c28c8d8c906b27ec4fb89ff1406056450240078eaa00d439a8723000d20ae648873090533bfc0e18d5a9037147401d920282f7159c0bd47d38c5e1f4a40ac68705810ff624e857907f9126e24d877090231a8c27542cb859626ba3fdc683036918a604b86288ff3042c12a47f79a7a389c0e18d948fb302ac1fd468b8d162da2165caf905962baa3e9c2511f31129e0fd90bc8873057c10443dd8426020c1ee4365985610e46cb433387e61a24253842882870ccc0a142bb85760de41b247cf869e049a3e5c51f24f101be07482a080d701bc03582088f2700d40e18fb48eff17740858e1a8efb146c840477785a648aa3b6c7f52062034a3a6c0430de11d2e342837d0d7d1d2605482088e8b18f48e2473f963e2c542c18b228e570fe41fb8579094513f610483010de1002600484fc80e30024038436980120da2285c0090a1501960048064850300241404719801237aa378c0092471039600480e48adb00242b646ed8012369208bc009022d163e004858e832f00240cb46e780122f02370c0090fb11b66004919c8d77002496e46ab80124b022f9c0090be517b600485ec8d53002499a46a58012425234ac009269d1a2e0048df28a8300242a046878012437a33ec00922490486004812084630024118467780121d2214fc009053d19d600488388cc30024826465d801219720f4c00903d1195e004868a8c9f00247ce464d80123e5231bc0090dd9082600482088c6300242f992368a8f002403883d488d729e42a3443f887e18c4235463384a204e2314cfd1006e459202fc53d09e5002602f80088343068484c46078a36181a30ec01f04fd184600691108c1f0034800460d831e315a303c2d320a917ee7c687c3185917a62a2855a8b2b47641fe45538bba0fba26bcaf715f212ac57f44d38a3a0b4497a44d18c1213c4810420385a64cda0fecfb7007a289a02fc05f09a22cac2a9805f09a6135c37386e103fa080c1c485948b6f053c71045ab93a212ac4e645958d7e117c0ef455d808246d40444559802e02222a9c55300be291a2a9c05f09a603422a3c51114da12ac5344511895a12e45c844d7965212ac59844618a0e13e42cc405fa41a176426b84d308c20fd402f851088c31764230453b801a46d2230c4610a2214ec2a38c7507fe316a2a3c40b080a313229dc4f7211914462888be5080e31d2288c411080a2f5a230c4f709a6135c80683f708c2144462d841117a51446205840d17c903d610880f48a1f1bcc864450da1761f5c3f590e286cb0cc41b292b706561b6c286450b8bae4dd2282c33d2609140e30e861100c113f638485f2811f075c04744fb8bca145434f85690c12205c7c5876f0eed131e28d840b0d3a1c5c1dd42dd858a0b0416e91fa892b0b6c6da401b8036235a234c01b118501c60388ec688b31c049074457a3060fec2bc86c0887338dc1698e168863086c3808389035611647bb442f81d600a2189c1ab0625105628c879d0f2e1d5c40091cb01760b1c3488e3c8797044422443af8dd21b7c33940f581ae055c03f839f01e90eb6108807f102a4caa1c8c3cb04b50da62a39332802b00543064349802a183a19ac01526c50c4600a8686835b00540d64301802a43da176c0150aa50abe00a9070854f005431b428d802a42e2139c0150b6d094e00a9210846b00548a34231802a441a10cc01520b907a600a901c837700548044165802a400a063c0151ef5021600a8164805300540144061802a1442010c69d09d5006e00d8853010a00941c2889f0042004c063839300c208cc1468d4a8037018404281e911ee006c1538025070e0aa448f8917037619ec2d386f1043211e448541e986f20092042c01b11de01840128237046608d41c98e69055e23dc0f482ed06fa243c44f891f096639da00dc061046e006c119801311e60d1c82d832910ee06ec1548853010a01f466841bb80c200941198607072639e2030c061054e094427e850504a601841538251037608c41199313068e4bfa129c55d11e608dc1198335065106ee18888f280c306ec1538251046e006c11884fd0466141400988f311de0d1c82d832900c20aa4042855d25fd0186153825111e60c0447b8233046e0ca448d905b10ee378c485884304a608c411a89170c0e1bd47498eab1abe38a41778273012a01820ddc2a704a200944798369072600944778233046e)) (q (ReplayFast.packedGroup 6 0x16f41528f81048a1a647df910100220ebc40a82fc802b11a42d685af002925c60aa850e8d7b185c42786bc91ab1774460d2ff150d22ce2ee88f10e0623544c185d9072a0de41c388f123ba0a942ee82a90e0623049a588b3129625fc96885bd1e1225c46af496b92d6357a460c2a9058e16f429892ff118126169388f0d0d423c1217ecf091dce3b6c9688d5f1d26145c04a8fc90ffe20147c5872322b20bf46da468f86b61a3a4c1c5d9130623c42ee91dd058e192c1548f091dce3b6c785869f09da20743cd883b019a357a4c1c61f11e12606540899713da2a3c94d8a9482d315d47fa40eb82d203aa4bfc99719d525f620e883c8e270274389497b881e25ea079c0f3077503ae07592d6916f22dc88448eb91d6326a478c5d911e125ee01c91ac92f34b447848ee712e33a4c48ec0390ad246b2478c5dd11e2357c154891d132e23ac4b5cf091dce3a4c01c8970923b0a942ee88f10bbe25ac4a6857d20262472478c96b11e209124bbc0a707f525c615485bd0ad2265c8d68cea92d71774243926725fe0aa44cb9128876f3f0c1db40af840a02ba4b4c96912d610342078f0492d735842058d5c923b0aa47b58a87148e28045958b2f136a3b6c6af81c10dee01f40e3891c91db25c44b5840b11d925d609f81cf00e200a24b8cee91e0a0ffc77d496f859e3a9a079cfc301e508ee11d8a2c92db46c4954496b9dca101477149699dd23b942088d5692cf33e416d8cae92872a444a18a9492cb26d4543807d14011a3e2bd868e929b0a944a68fbe92c7198446e4961823e0b024afd0470b35257611087090739256e1548434918b16e436280ed265d23064608a8f118a26845168a9521ae2a0a4acc0d52031255e2a0806092ab076406649538ae621124a8d1e922b60a824a7c5b9128d2536152837922c1252e15480cc91e30aa4478494781da0a82478c7092682033213dc291128e0aec13d88f104f1252629691e8928f0a44606460b8c6e0da43244605802e06d403544ed8c1613b4302414182a205024a2c2952579250e2c18a869283283c2c18a00927f36a41348cae927b4c0c716493b99e61a7467b484b9096388a49cc709202524de08f82c2926b24c406689338e0a404a498c2230e0a0e72090c12108c50d9683686be85670acc1b2492f921238d2496c1d703a608222bfc6e90afd24ae27a907c92530b0c95886d8924f00f483f4925921a166a46bc1c511ad21c6119831f09f921be43788710812103c6f245978a5215b43568596924715d41fa4921a59a047e091811f0411247e2ba83fa91af1a8c26148698e02235a2bac57510d124760bb82132105246e34a887892332cac5968a0105162b72488c03f1221008e2ad8022922f156c44a49158df61afa322c645215d244e35181c721d1156e27f84f70ab522ee01c88ba922300dc01d8d34921f0a2c58545fd8dd21b942fe82728b87169c2e1490d8a521acc2b68598921740ac330490992120b541648dc292133adc1678dde920f241c4848e3b080e3502484c3ff08063512483cd431c72103472444e196622cac5788a4709c22c42482ca3f15fe0dc457644fb859a13ea3b6c03d0ed916d628c80ba8a2312dc28842eb809e0baa199c5b5066524062f88c8c8287057c0a1474b8e021d2a42ac5f910a923f6172834f09f213dc965827e8a9b153431b400b874a002a47dc6f5226923e637a9092804f00ec01348f7896e486247ac2d505ae3752143c309050e0c322acc00f0ab1176e16b82cd1c39173e2e785db0ee123ce386919e85d70bac8dc872091e313fc00b9000851b4a8414648ef9dca3bbc1ed8cf291db100477b48eb99d6103c67b48e988123bda473cf03038e357a314c4090c5123964728ca10802329a472c40f0806346a26ac4d50c6d238e37e86c0915f0984457825e91c327bc43582d50039237e05583f691bb01ac80048db890e11548ea48d9968e28245848b4912822b8a46bc6830c6d235631e919091a31b943604619941e12d4500426784ce186218cc45d08b60c621a4c5af069110e621c8cbd20b5233e23b8a8a8a9749642a546398c821542157cd6308223c1a133c2af0c72099a281c5ad0b5e140c1d748cd8cc2098245fd1f3117d232e6f1925923a9232627f85070c92195a463c1d301fd230e1b4888a917f49648a183d0815f07fc05780c6917b12d445e485586ba048c16242a78b2616442eb85d5054e2154356850a917b12ec51b48bb807a34b2307c2471f0213d430748b9864605b245bc57b0c6d05665528a9d152e056455148b384f22184373419380e2064c10448b19e623c546f086071d7122be27a919a915b091c7c084f7001e0fe2455c261240e097a454c46f089d1af637e86bc914f16442c9816511052296358856f0b39002600485ed08c5228e238856c9137267403f8a3091330bcc3d34897869e0afc28391088be717b42f940a9815209fa44ac5210b31194e37a86528e27028c21441899b361c4c1ed818882830504014457f8dc615fa1aac3550dcd224e0c28fe2912315b42cb41218242113a1abc57b06ad15fe2bf86408d1b1a3471f488f8a5238f42cb4861802e21821abc35704f5223614483fa8e8b1c143a2488b80e20f5a443c06b04bd2216395883c9107190431b48818dc60d4c195487f9c5a38541698d948ed735cc3b58ca490fb01c41e948679c56) (ReplayFast.packedGroup 6 0x44821aec2a907260e6c012835d131314ac2cd919913110d76361835d14fe2a4c5168aaf9aea2a521aecaaf15a62b2c568862d06b92afe94a8cb10d8629520acc159153d2af60e184c490eb2c9c5978b15165a49ec59241a7834e3dbc43a891e955f2b44560858315a9072e0e58b2e89c320f427044ab951a2a3c2558a9495572cc452389b511fe240c58890d7165529ee27d8cd694f334ac2058d2486c734341b18d06914f102c2008df48c7334346838409193d164e2c985910c72229a4fed1990c9224324fdc9fd13f529de30c8a088e671ccc57c41cb964e2ca45958b110396291a3dccaf315e22b5c57b87b915d9162606680490b11222e2b6888a82a707440a94a3b94f2118a4eece8b08364bc44bc81c7147d276e5438a7d15062a243dc8a8c939f0e841d18f32917b132426684cf172d1aa62d992f88a9b22f44ed8a3a88d714442358a6b14f612bc53b454984c21524815854c8b5716ac4ec89dd139d16ae35485aa93bb12bc4ee49db896e2b52354c4b50952276a345c68b0a750cd68bf83348a2314443544aa385521662550c6f91fed25161bd90dc8aef0df47d5429d8aee0a721fec0ab07f9095e1698256914f1bf445340098e12002222bc0a308ad099e012826682c325140b04a9d94da071c0e28d3295370c040f044b995fe28fc25c8af893c7003c4f14a97834e078253cc1df034a06ac2274a6d9b8e3b640e18d548bf3046c91d85f9057929a62588a4e91eb477c47a49e5816a2a1a4a3c6c5055505860b08636857f2be49738afa82470b0415f8123207d241e37f9066853b0a7486648c19182279448348f5a3fe1cdc2dc88f5128d298e5318f0291eb005c132484b909623d471682d91b29135636e84d494c73b9c2068d5e94b7047c15e46a9a58a1aa24bcc97925e11cce39984a9096e296a52ec06704a9295e65e81dc944f18b40ab8c7d08d927c60fb92a693df08547aa49e585ae0b246a9433588d246c419a487da2fa21f24e8c991003922fe6f188be92eb11dc88d46bb83aa25d2359c33f0abd1aa65ca84b11749194e35686b30d750f4610784e282eb084c0ba435d8b8248cc329406d87a222fc35491f307a61404036835c939b0c6c18e835d0ee208224c7ca57131e2974531498f86e60db45b7498d85b236824c3c2d71a5209a47474979931e25e41668e1e918336b46a88987080626341688eb2879f121c22a83cf08e91d26460846282431d2409045bb8b7618da217c0e7085d07de36f81f6934b473c28e824322a2134a370c11f0dc1097601281e31ee23d9c0a6914304ba13f24cad21b0615036e36e80da9327169c2d28a9a932307e416b89ee931f4bc44bc8e5e931b3b2c6b642ef8dea0bba2ddc6610b75262e6708e6d04d238623e9c6f50fa5220e7b98263110526260b286be930f38bc75882d11e2d0b8688e82e10bf317e4891435d84120d7449b4983818e0cba4c0cf271bfe25fe0e08d869217242c800497985920b5c76b40b78ed627bc0fc8857012a147405b447d88fa0f4a4b5c1c5038e34e24a6cf3b1b0e100c7a944a183561282478c6830cd641bc24f81ad0402442c03a45db9ee20cbc0f18d7f0e410f8e2ed83e290ab098444388550cc123be66582cd197d235605a80f69183079415945db8bb6396c1648ed289ab1b8c37484d48fb315c43ec48b3929e3dcc362488b86d201823fdce331b2e070c69f475b828a412a32bc403081e3d5a30ec5791ffd16260ea8106876f0edc2c4435b84c21984342826104be221c330801700321fea126d02d1a1a104464f41f99a523d347a041618af60d6c30e86e0802b0584242801482c3195c93180150cae051400a81f90cae085c82984a702c2412c0ad93290bba06246b7888b09ea14047c9875b12560b040ee88ed049a4bfc6dd8aa08eb7005432b838512b907e632b8015028a005432b821720a607742ee81f9002a195c1c290508caf176432b474984020d8235ec9bb016a293a32bc94b0bba195c9688a868caf00544ae85bd25fe357c4a689788c83117c36145af813a10a22d6c3f30c81151e212854689d71d6c27543b3814a1d221a4c6ab21690ca608d86d885ff36dc58a42a787ae222c00b81b485033d2c3b5823b8822103c79d41cd87a20f4c27f91d081e720f446040158bb2005424080f283133b9c1d98cf481e7005421585dd0b7a06244b48f091abe23047738f030072073478580f312d6159c2c58ef8839b14c488082ff039903ce34e80f2839b3b6c0e38a468313174411d85dd1e120aa48db80cd01620054273842b0e0e40a49a08389035e074c0ec82450db24bfc0e688ed1ffe13fc71e85471dea0624477869d155508ee15480cd002a1774383934103f3091497f8a84839b0aa44d289f1155e2af423b80f5157d005645985dd11e21c0c23480150652073431e81630ce6119c32b81f906a60d2434a41f9839a07e4381839c802b176400a82a9047616b44b4423b802a08ec2ee88b3048e3e0401585130b7a3c2477383bb0f2e20047e4894d1d2500562ec85dd047623c41538703002a0a0417ed0570ce50a063578280854f177497f82a9130108ee2ec823b05fa22cc15345ad8096032c05188ec854f177412292d0847723c4234823b054e23c42ee86bd0477177497f88b311e21c0c8098a8f152a27b411d8a7e85fb235445990a90bba23c446a88b30e06))))) (q (q (q (ReplayFast.packedGroup 6 0x6c1548151029a117c22a83410202082416483f7036a1d2c2cd883d10e90b268a489071252166c4ee82c924c221d20f2c4770726010c151804f001a006c346833d0672197c334825f08ea0794347c97907891a360a888db06810f1600d82a9078909de2b482768cdb0e4c9314573922222ea1e2c9f915ae2bec1458af8844b084c11243659f1e4382190c6df11a107a629081e91ff10c762a18ce285e718dc18e871885bb0b4c916427b852209ec7df429b833241e214ac5d3122d02260088019011109fe1b2830a84cb14ec29484370b364664486915b078a10a2052c0a50c4a46a2052c5d90876139413f80a505560cc414c82950a5a40bc822800d0022214413288910a0221a44ba4295814a0e4c13f833105560a6414b84e509ce0c2c370874b0b3509fe2ec843b09ce02941558331072609fc2e5829513e20a6c27c852d06161bac16e897484ff02941c982ab06621394273859b086e1d2c4a780ed0dc225241854261864209820a4c5d90153081421b859b233207dc0a440a58bb210ec2ec82f3014a46a44838331055610dc459919911e9021e0438b0c814b139422e819105e615cc8d486bf0d0a02a413f8017014a0cc442f43fd84264baa164c31f064208241fe82c882eb2a0454989ed02ea2a3a331c473090d191678a88331e51190e2088d208c73496445f416182c23b32314c4f707f1176e06d85da8c0b169c95a45bf9ee235fc37343d987b23dfa2ddc477241116b625b8a6889c324dc19744a595de2c8c5808c09161d1276343868f0c6d126664c80b319cd113e35b859a887316b42bf4327864e191485b44198a32428c32a436986d20f5a1f8c46b1d150d7e4728638819f253496a80ce86bb10a411dc0ab04761dc20d0c66f0cbe10a442e80ab03410d667e2883a868f1dc41af88b6859315d42dd42a781560fe211dc49d07f5087e6dd8a7e8343127448f41818532190a0adc4d508e9006e08581090036051410f815b23ca066a0adcac1003504ee19b905b21621b742fa8439073904863368f410a2a3cfa079c5150b1a3f0c7db40e191de0b2416b8ce881b3102c861401b8212042c00d40c58552157c078876b132202dc0e392c28037031400d80e10552087c4af40c5843e006c070839d0dba0aa4242855f208e11ec06280d9216242940c4873f162a04846c640d98036038415484850546120c2af80f311ce0362079c55f1db5006e085848301e60384062821f055211ec242801b0276418c994815b0b36466423084330d721adc358864908c618dc227841f094904ee15480e1090a157c23d80f306d6031410f8147027606040c6887d046a10640c488d2803703cc062821f0342051c09d818108aa06348be80df046a221400d41a1843e038415484850abe11ec062932905464b441548a87165e2c9c5968add0fa62c0a0a4d251085103ce241810b01c2414c0a4869901c2414c242845f08f6051c0a48455027604a4062821f05520a8c1cb8c6101e616042cd919907e211841be872104760684956862b0312298c5bb8b5316ea169c2df41a187e20aa42cd8c6103fe06841ad88f0847707fc85288f1054d03ce219836b01e62b4c0c4823a81e7429420e80f283430dac0c481a125fe097c46683590c09068655c8a311566068455a42bf92123b0c49740d9947a28b45278a5301b22902070c10b01c108ee5228b21163a2c6c0d0c6630341072e16889a481c3064407041c9a14a0a844a792c8835b146c38b40e186760382090c23b1e7e10347b040e1872611ec07080c5043e05bc154833705461acc1238f81220242a47df84f509f2003400883d705821b0c0d6873f1162263c8fd8120835b215c3b5801d10d63d2c0fc84fb03820b640598a5881c30d1c19d80e0824b04941ae40e1830e1214241847b018a087c15483ef03920cdc1c982a3073618a41548499057e06b415480e1145d06b6130835b125503861548433039638f491382a908660154969846b0d1a06b4270841d01c1072e309862121d61b0413986830d0a05942a8841d107a072a24cc88f08c227f215fc20109310726154821f0906061c314821f09060aa41f7848508f608043a485810b36118419b839305460e6c1ad896105662bf40e492f1147e25ac15f474989060aa41f780c5066e0e4c3a44a2f95fa072457d8af515d61f4c56b41c9955228bc0e48aa48e931d2436184b9130228fa314d17d0865165637186db0b2d126608f890086bb02ac24c8594818b18a456580c3018a05141ae821f211a040c7bc4acb843e0d74314810b028a47945654ad38512494a314c10b021218a2565c45d033518a622e902f06ba116c10f82a926521214314884b061a157c15188ab25fe29fa314c2a906ba11ec253848308661664831815b08a2121410f932920a640bc22d80f10abe0e5c56582c720860c241bc82c50dc23fcc20f846b0c512b2e81782a90abe0a8c45592ff15960e2c8a48ad188d63c0a565c39721a6205453f855f1b750d76084835d158305141c981e2957f339c66482d11a5529a659f8a6916550d760c8835c8c5318a46c34689a29235ec13f8689093d18a672b8f610c523d4a1aec33b03321214241847b08b60d7419b824b0552157c080810907260a8c21988ab0b322afa4c6c987131a397a1aec33b090a120c23d845b06b91666295859922b646649a28571001a) (q (ReplayFast.packedGroup 6 0x8240e881f7085201cc2ed834085932c9c5978b2d07ca2b72158c6e903ee2434190426783122c5201bc03722f64892130d00d11be077211ac6830e020e2435f41ed93f2084c96f41e595e21b0c57f81e51a0233ec2058cfc83cb0794687869f1a1907960f28d2b03cf1a8469141e588161a7c69241bb935e2bbc0408a7e836b2bf44fc8afb15de2b5c0a589ae82570de40da4051870e1c0419882230e961b84185805125e2106c7458119838e01d2071c9cd12c1037e37e85230d5a16442e4884712ad031633e84e08117174c44a407b92b610ca03ac07513c2120c527807b14a601d404589e080f7038c03ac0df14a201ec52780c314aa031403a8a46818b0a8c51e80df14a2030c52a807b149e084c2d380c481ef1bcc095850e81bf01ec154899f149e030c52a86f30426138c3f8859f145a01f415280de818701ec5278213145a291404180f70552267c0618a530dee492c86387f103de427a061c0c308f2292a061c89f018603dc03d8a4f145a185c0dd8a41148a084c08c87390ef21d2c52192bb147e0cf41c3845905da099a0ddc87b05da1d1207bca2d148a020c03d8a4f0d22084c06188a1113a294414583dd250628f43f787f10e761eb43e8859f101e18d41ef8a410376294c31e82a310d211e44cf8a4d1496170407b92ed02ae0f0c28b840f0b4610fc7ea41bb80f6293c1098a2d0df24a0c52287ef01061eb41ef87eb0f06209c348925b11f6194493990ed0d9e16042ff81ed040615dc3618a4306d60d2a0a9c5e5021e21620a8d127025707bc85f40eb82ae447a03dca4501d628f4095899f00fe035410884771496055c03d414b81aa169c1d6412b825628b20a0c7bd1fa504ae0758a3d055229442d384771496020c216812b149104660ab930a81d703ac1528a510902294c23b8a4b245228b2075c2a3133d037e7ba8a3c8187291408c8a530186294415485b1133e292407589e101be01fc1088fcf0e521f449478477149503ae0618a510b6628f42d88a490552267c08c8a53148a03ac527847f149618b41e08fd30f761f043e8872f08da079c0a08fce81d7030c52885b114920aa44cf811914a6291437b81410e81030e08c8a53148a168499588130fe6052c4cf80c313c203ac93d8a4b08fe4cfc52740c38296267c08c8a530b42291499588130e5a01fc10883ad1f9e0354061414b8296046452985a1148a4cac40688270dea006c4f080c114821d7c39d8a2d010609b413582b102ee093c52582db143a28fa0a5c11914a6168495a4141810228b208cc1190902293a095c157212e1eac3d686c9101a171208ec0d71f9e0e7c393411989b2037c071c48513c1037e52780df149e0aa42d880e281d729244f0811901d6293a08cc5b114a2168423f8a4b2656203441382b081d729242dc8a3d0b62294437a90d51c81038e26c843481bf294437c85a1241646ba062c12b148d030e51e85b91491022e00d899f042a4b7c23d8a4a80eb267c25a86f3042a137c3f8880f0b061702036c5711b25010e021822300360aa403a81010de201b4045842d0902154c22e80cf10e9022e00d8043044604043788075004a2a6c03689450546005c13c8f8908be11742438085078a0ce42fc88c080eb009402180750402037c071808a80eb010c012810b07360a8c111801b0de22a6c0f08f710a12005c7b7885b123e13fc1308074811708d408e872a810b006c154891880db0e4c111806d01862a5a036c0430726009409f823507360a8c11181bb010a19f423c814f00360aa41a084770c8e11541e78929119501465428051085a03ac0368331054611dc00d82a9106a2a2c549924105de2a42036c10901d6006c1a082a90abe0144385845d085a022c02182230546117c23b806d0282080408c81530de200742df8f8901890506021822300360e4c08081e10de103ae240805181d60ce402840eb8116010c111801b0552121c0a0834111b605ac15192591bc608dc08d88b5046a19f427e839b01d624a20a0c33100a304a4028408b803641e2028c01b055227b45488a8102a22a3a021c14102960e4c02182a3009e0144006812900360aa41f789ed152229f45428a7f0b4e068419c8669150205540458a8f085a11f44e841a1950a0aa4548801b13da2a4c0d083fd151d06861548a910dea006c4f6842d15124724467415182aa022a0a5c2a303420e6c007800d029609f495e857b0c6e11c41b4414b83ca11dc0a582a90865052e1c9804f0086012415181a124b20aa41f792f103ca11c4239839b0022003c1118413085a1074211917d0c6e05442cb84610b3621a434281b50296176c2fc868e82a30124021804f083600ac0788e8d1f52392c021815108be261c1e241e58086012415181a124b20e4c0278051001a0aa41e983d707de10748cc845f0d864a5441e8b308283004c007800d0281068602480430342154c1c9804f0022003400d8f7103ca05b4198831f0636117c4ee41e58342006c0f284770d190796008800d00360ce423c816c83430e4c02182a3009e0034111801b0552079421680e322fa0fbc34683390cd2068412f86e5083e053422a8915093e0fc20f2c2a907de0e4c02180490546013c028800d00360794164848702a2053422f833904be106c9788e8b038e0f144c88a44859312040f2839b0726010c02482a3009e0144008800f0446) (ReplayFast.packedGroup 6 0x146154859b233239942c0842d02160a8c05b805107260e1c85492ff24b20fbc0c44051819e014205bc2a901e20c6c5478a7d0b862a42028c2230552166c8238701233239940b3842d0202042408582a301e20fbc00e84a5271a15c40368aa30a5a26441e280b7066206dc1ad8050894b0aa42cd91991cca1ba48ad8623124a14b44c883c487df0aa42e583ef2719033e154859b0e020404067884511461662067c41d0552466473280850212033a042c42d0546021224ec48100f509ae128826a89273fac3648ff688fb191c33a406180c205942b686c088cf0f9c20883a518a63d221f3c3e7205e351a1f3c3e708ba34e2223c00304850f9e22d8d8f10420f9c2288d8287cf1d4c40482db0bc621046c343c785d2119a1d2c4930a3208a423e8409080210142b383a51e76361c026845d08a2116c9358dff1eb63d8c01d882108ea178c3a783e709e61f0c386844700ae11941e383d91e9104ce8d98132892711f420084051e7640bc72b42b985b2043c2f282b888fb11f46be84111ea511fe2e8843a88fb493c23e845d1bed11f623e902f1c9511f68e38f53036e11f422d8f5888fb1a7424984511e9d11d67d787cd0eae208201bc519006d0d561008354836b03b40da413b844204ea21ac411122510be37f828888330df460b43b7876215ca1d9c3a5139d059e154816684bb4b8c12e43838466220a1c0c517076d0c6e4f6801b13410a7634283830f7d09f61d9827c84ff01f488a912684a727bc54741e580ea27944d0418d88ee48120b3c2a302ce166a0bdca9d14da35740e08dce82cf059c3a590ce82cf14a48f4412b870a04aa0a4c1491c0905865bd8b710b062df201bc409012e19540bd8567081200dc259841882b3032c389848300f5010602093208293154c6ea406780ce3eea08bc10b090a0232074c04126d50346051804b1fbd031e2ec859b0212471c039843a80d701d453485ad01a100a69b6809f013a063400b804926d6019422f845d08e601ac0bf802909ce217c355831b063e0cc42a9864d132e01cc8d481e5157e25e40708f0f150d00a69b6804926d600a4066809f013a06340ea86ab087601ec331918480d72554066936d00924dac22f845d03aa1aac0a486c311da10d4598402988f200a433885dd202201ac00b917f17c224ca035d153128d00a62408381090a297c3d3896d1266297c08b845f090a1e9c361845512da12840ea90ef039e11a4024865f0cde031c050802900d60584362929280d701ac0b3898304120a7424e40c794be1154242896d09421e9c0ea90ef039e11e4240806508be11cc2348049018e0274074842f01de01ac5fb86c30bf209fc0ac40c794be045c22e845f08e614d422a848512da12843d381d521de073c240806508d2012410482530052031c03585f904fe11d42fe842888eb1b0c23c848120220a940ac427f8d863a2c4bc84d682b3056425583e284a70754234827f087601ec1298428822f12144b681d5039e1e9c23c846900921aec038809d17ee045a239c0cd029e0912236c4a5164110d64c28edf1db21a7476e443380721f72211c1c507fb00f409b90311f95037e29480df0ca50d560ff835487e3146c30440e38d0e038a1f7c57110890f962f58f00865b0b1c61a884a85c30b947e341ed95fa2be40f68af484ff1aac050831b05c104f61c487010436053c2aa862507524b8c09e908b04fd02be057857f06590f7629385e8879f148c8d043c3838201d21d6c55f20be005218ed10b002e0c7205fc0bf1f810e7e76b839f0abe177476b439f9dae19c4757439b836e471a1b8c0a322150d2e0e180748693078c03a41838a4e150c8fa40bf83063f8a05dc0950ec61c7c4008d71017e0dc405d43478156224a0c5c1d70a8e24b20bfc89903b2062c0bf834885db2bac5778aff15f226bc4b889f884c33b9c2058f0283930fec77b41a5a4ce496415b419da52e492a039c481034a01cc0a640bd8b76153c00a4073833a10ac03984e708a63ddc13082a905da184c3128265034a120c23b845b0392440483c838924c617740f18341016218e41a381f7019202f416a899715de1ee41b1840b1e950d1e58a8b25136a2c9c07a8a0084cb09948db82c285db069437f82c98d0a4992132ca5703c507260ce842b055249320cec073033a0e240f141b583921b120cec19d04ca10b40d2807309ce1bfc1c4861b231e077c875832108ae041c1008347009610a423b8481090615540e481b5034a0e2487583210dfe01cc27381df068e067430d8457040210a423b81c909020bb42ff82c8836b07dc06480bd05aa06d2177c47111850bb60d2814c84cb10b40d286ff08b60134869905708ee0a24065853b07b205a42d741f78bee229c6f384051bc9078626684cb170d067621b807303390746240855e834b0e242ec807303c6042421b807309ce0e240ef81a50402078c5b0842d0856074498b846104ca25d20e8c07309ce15c47b7838903bd02a69838fca80e701cc22f84551eee02a41c484e70d861f640f040a9a30607643614073829e498c03983890212010a039c48100e608140ff814f24c611a40c884e703a245c41c481e10092032c29d847708be218443880a903ee10ac0c9859283a30e24320407388be01cc0a6c3890d8501ce240845f027e0534273814f24c606442c484690bb2118421b842f09fa))) (q (ReplayFast.packedGroup 6 0x42417c805901660bc417b80d383f20d22060c40b0845016602c82f105f2154c797405981820bc402c82f701620d22060c2c705e202cc04c81e700b240bc0808225037203040e18f1081831794017810f081e20ec08181fd07fa1e543cc86970ede20243bb82dd16b2034c1d08079018208b485941b9a05e016404c810101660bc4322405985e2040402c8f2d05e2040402c8fef1ad5016616382f1016602640dc902f03ce060c7f78bcf1aca359c1ed8058837340bc04c85e50166079c01782f1058e06e42638f2681a7179401784c7187e01662f2802f01a61df497786970d2601643ca41b985e23c4a049c03d07421794087840f020620ec0fe83fd0d2e1a4c3ca8799041606e43b788090eee0b745ac815521a218bc3c387890f0a1dec0fa87fd062e024c2b2825683cf079c17881f7053640bc67d82f91a0602cc01e82c7013217942638cfc83ef0a6c17c80b30132079c0fb810105160b1c087902f04790a2e81782c70bca145434f8a7b007a080c27d810d07e206dc64b881d00961e6c936909b19b107de0f3902f01660264087829b02020bc417c82f7058e08f414581f706910a2e0db8171192508f66878d2514f2145c21141e7a05e026414d810101660bc417c8d2b1a0234341458cdd047a079c101428b85f2040414d8d2b016640bc686809905e234041638345035a0b74653877500961cd43fa81b70572426c68d423d836e07040b88ca683ef1a7c28a8099053602cc1638fef051505c60258a64821b00d40e081528133154c16f82f11d6e0b1c16f80b302020a6c17c839f1da23b5467286a1038a14540178bc51d9e114475f8099098e102c1fe83db0bc24ce40868ec5091222a204cc40b1d7a1e644048797100207da02cc76d0c0e082c3b782dd033e1ddc087822f007a0e840b8834d047a016404c870c82e305c43c342a38686033a145c20302a600bc685426d84da07140e18d6884db25fc793426b8bca421a11ec747105e0302112c5150a363c52111c78d06e907e60e281c11b1507de34f851509a103ce08184f101e506b60e08035021e17941a2901f026d068627d82b91e71059e28d810f0bca47320a0c1e3192601d2069c1ad01a504e62b891e6816702cc08082f70aa6380a080c0430149033e4318fec81670be417b8149058e033c34f80b302720404081c5150c1241dc41d410185ee0b7c0808d3105f20524067810309f634ba081c2df02060bc40b34139827240bc08180cf05f20bdc0a482f105be05040b3d1df270235ea0a0c4fb1b6104e617b82df205e36e2059c10105f20bdc0a480cf0d3e145416f84f10bca178c69880b31b7e1634402879b107611446dc410382020be417b8149019e1a7c28a858105be40bc437810309e217942c68d311b7a36e440280390f3649b2081c2f70b020404817886f05f20524067869f0a2a0b1c304881d10321e6c400858d0ace34dc41d8de482030bc417c80d105ee033c29985810d86052434f81f7166103c60348fba80bf0e8c02f40cf85e20bdc2a98dde817f040c05f40c386e601d205bd27d0ed1021659b813915d1014625b807480870144021849c803b00740fc82d910d5014606180b700a2010c151808515ce2b7c93d847715c1021606780c3016e3184021810b0036169c0428b3514061bd4995888901062034582860519ea1cec1c9833102ee33fc16c8af2810b033c06180b70212042c0288c61003602143dd87b70f5a202c47c8a0d0106425c07840859fa60214078c477167902167e990e111f220340428477140902163d68083010a329420183de819f02dc02182a313260682061c0b718c2010c15180c3162a0e941f08b21162e2b6c1b288f8818702dc02885c1101a209c59086f5225a11dc58c40b785522c7c1548b4b00360aa450582a318c2014405b80430552030c56280cf08ee2b32067c141251d030e084810b055203c40418ca519ea0e4c6908cff086a071c693859b00e601d205bc2a915c90216413875f0f5a1cec041865107be09b492e817680a301ec021c2a3055210b402180c30446014482380b7010a19a43614085816e088c0289047010a10b4084801b090e15541a086c308b625f489740b7808610b41518581016d0146216804300a20a8c15480c38e7e02de00d82a9163a27fc58f85c315b501461b58043010a10b400d82a90cda0e1c1be8b1d161e27fc5778b1f0186067c09686f9096e08f2021c051085a042c151801b055202dc6308043168e2d145478ae3141218140418cf50bfe349c1c986c32265010e05b82a3055203c4021831b14fa2a441128a92808702dc6308051010a10b4084810b0546010c08080831a41010e151801b055212d425b84a900ea010c931816714ed010e1c981e30a12010c2aa8b42816f0144042842d02120a8c05b80cf07260ce419e826b051612dc021834884d7006c1548b4515c62824584808304d61d743af87670ef22034249428b8552040410984dd0fde1cec31a890f15b1040600d82a9141627dc94090911541033e216808500a202dc084810b1262033c080416795d20a2c5a641018546006c1548a09141627dc55085a7102623dc3f9807525020e2430c40cf810633dc64d841119e502de15182a901e20c6c5478a91016e1be48d789430fda141480283c5019e24c4931836b06fa01d4541812d096e3f82067c3932631) (q (ReplayFast.packedGroup 6 0x2fd42398c07007e049c63580a302fa073c0ea813f046108ce0458c8503d600f409380e918d5019604581c100ca00f40548bc70116070401e80a919161dfc61b406583e607ac032808b0382322c156803f015101960f581f300ca3fbc04581c1181e2f9c5d68233232a469c3ef806917fe1e7c17f8c0280cb022c0e0803f01522ff40328bc6855b2fe42398c0a83e70704029808b17c62f6c205916302e600f49b441eb83d6042402982ac83d7014c0f581f285bf30ec60040a98a3602a20f5c03303d508ce205935e83e704245e841f187b60a2c7eb877c83d704240b9c1c10a36014c0458be317b602a620580a926bd05865df840b178d049e12b87af24d904960e1800790420b6c00340538382049428a81610072103c8198fcb0f321f8c16f8c7702c2070409280390a2a103c7e587990fc60b7c3ce87570f2a1e7c7c5805318d605cc7e88285058e0b4461f8c29024e1f3c1a18d71183d05ce0388c5f180e0a2c17f8bbf00ce30520b0c30b08a20bc409281c102c231a49b287c70fc20b7c6354161861604940e084cb099a1324629902f068e0c6c0b081731712104463b8c0708ea4dc20b9c07b066640bc0b993650f9a1f1c3ab87e105be1174603882117e905ce23c8c5d05fe304c1198c7b0a4a151426a83110aae173c251416188ee022c217902f024a070426784cb03d607c40f984cd02c22e0c5cd8b790822160c5cc8c77180e0aa4241847513a605cc50f4161a05e314c05884cd066610ac2168161069a0d544e589d70b0627521aac6d703d607cc36684cd06aa2e345c5869d207631dc60393610ca90d5605a8a750b0629ca1a6cf6f043a284218dc4cb099a2ce4629847706350d1e3d287c90fc64d9416f8c768637475481784cb09922e3c5bf8b6b082211e45d1847b14421b5462f831b0f521e943ab87c90caa4d94602431b8d9a0bfc7cf430b824a07041858c4f26ca1f1c3f082df18a10c2e1788c4b024a022c0e084cd18a21a74208935f0fc6200c8d58c1d060e477c217844b17190bc60e081250812133c1f687b30fc64d7c1788c50860f132c26684c926fa2e22178c409099e0fb43d987e326be1f249b282f085ff133c266926e85ef025c26784cb05fd049604582f718b211745fe8035190a070c09242ff880e4d4c17c4125811611745fe81c1205e11446078c7f05b647b49b2407188de10741e988bd024a139c03842f78382022c17b8c7f26ca1f243cc8fa519090bde0458c850116070426584c91f4a10343cc87e3097e070c22a8bfc85bf10449af42ad82162ea2045c1c1055a0b7c17b808a85f3132c264840726ad022e045829517bd022e045829518dd022e17c8c550ba61484045915b0ade0ed432e8c2e85f3146c02942f783820b7c17b85cb205e0be460585d301160ed42b7858e85f30b6c41085d90ea620243a78f8d0a5621142cd91e90d2213b432583b518de15ac61142f78a560ef414a8bf885e3114463b42df8ae20ab40e0808b027214ac2ec859b0d222f7c62a8c81099613247d2840d261d014e201805326b50b7623781b8855b042415642cf899613241ff84bc855b176415680b10b02471c15cc59b0dae132c0f581f30d9a1324039931717423f944ec42ad8bb2460c2cd82350199064e885841d014e02ac0c9807a85471e7c3ca913680cf011403342918a2e475a145c4cf099a01741ed83c884af10049ae41c1991e154c61c41538bba054a0b9c07f038243140b940b7816e20da11ec34f20b508be91f8afa83d3174c08585210ae245a421b843b0842107c37f834703d21cdc341854082d33fd427f8168845b06a41bd81de82d33fd4432816883df1974700417980fe08443f787f10e76167c0bc81ef0381037e35c802501bd064e2738192844b43ac2a88060841721fc1058149059e0e7a105c2d10929080e28c8202812332ec0488ca68407145471641fda2da0e0a0fcc2a524b107de15685ff025205c20faca8b15222a2493d8a9283cf41e40e6c99719e9070610890ca837310740e641ad80f611fc21440f1808e03c20d0c01b032a1a92079c2d9081e1a7c07941718616016418341678bba0f720accddf0aa6371a0a9c525260104d65008b1501062a1a090c2951bbd043617f801b13fd040e1488357072a0e5c1aa896281a7010c15540cf80b20912060c69d09d902ce1ec8158813f147c01f823f0eaa1e6c41d409985ce32f2048c1c31a4501e632d80598aa6026404f80590166079c01782c7018201e428a869f0736054a03cc0c10a660304025809f0132040405982f90242034c03c8091019e0b743ba87350c7d033e060809900b204041a18345019e3a8a03cc09f016601640f3802f0132043c1178101058e040c086805b00f21dbc3bb82dd061e0d141518ea11ee6399a03cc02f0e621e5409a80790ef904361d0810f045e1c3438a8731102e1dcc0b34103874201741ed88f281a702cc04f80990182040c16e876f020201640f382c701a5040e02c809902020d0c1a280cf1d39034e025802f021e1cc409b81b702e23a7484d81a08183026404f805901660a6c08082f9058e40bc09080c11e7e36340e0810f124e0ff40d68f4b0cae45e475140c180b2027c34f810105f240bc090809901660bc417b82c7021a1a7c0878d7301822604101409f8206016405982f105f20bdc069804b0196033404f8e208207) (ReplayFast.packedGroup 6 0x117c0f1409388d20862001c0030125022e0018f908107000c38d406d8d6a1abc31b405d853e258a029c481206901267838e2705a23aa2019c84f1235008e07182b2800b074c0c54003800600cc2a18138800701240198003000a4224624802318ce01746019223011630f45f7805318bd01760018c5f0006012404180030066008c63380052112312420580490f961e543e1935501bd00ce0018c630066017462a40338092117c6408bf90066114c63d403381a2302c0368033000a4d543e487990f9647041ff8c8b06e231ba036c0d1009201b40548127175a041422f8bab0f961e543e1935508a62ef2093c0bf000902a60018005176a02a4618410580062ee45df800502c20ffc1b88bba81bf117c5f7408388a63172036c003000a012406f845b18920414036808281bf012422d8bb680a71a8c02940d18092298400240a9820a0102041c06925b501960188269047d000e024845300ca017400180050092132c2648c4f07b631ec5de8023242a041463f8c1305fe1e943d187e30f62095c6348335036e31dc20584be80cb000c02e8065189e0014024808318d203440548a61180903460028109016231fc8e385d9057102a620082570f5e485a041c00300ca001405180831f822ef2041c00300ba0194627800501a23014151828a80e31994630406588a60122001c05d00060124099800326aa1f1438882ff1822019462a406d833230ba032d2150091000e00187950f3e1f0c9aa806c8007132c266806526aa111400180a917f2008c5fe91c117e901963e2871100ca01b617f804900da01c490a845f17d101c60028bf90c1a3062036c28b01522eaa032c7c50e220bfc145804900ca2f0c90a8bae80cb00f43e2871105fe00140328c451831019617f8005188a008c60d91c102b5008e0118048800b037c032813f0092132c2648173081a001403681c3097e1f7c3f187c30f324d5441d80710326318c332808280e3037c633807118fd01b603680df01522fbc20e8bf908ee06c2002c065027e037c0548049000a2fe4332808317fa20ec0938794800b019409f840d099e132c26684c9038612fc3ef87e70fc61e7c392879913ce13a41e6800521b105ce06f813f00ca05cc0be8c5f1902056c234879f03d21e5441d8c8482fb01b406f841d08ee47f20b9c0a917ea037c09f806500922efc2298c7726aa1f143e487110f320a2c41d8c5f19020c74642415b80920bfc90a8c14824f1e7c17f921517d1037e0c180a900ca012406f845302f9037e0c180a900ca04fc01c804926b61ecc3f1812702e6056c011c6650ba6037c011415b80ca02a464082f917f101b626584c900da2dfc09f8065171e10340ad84cb0992133c0368b9d083a04fc26584c9099a2e7c62f83db177e05fe23d907882b7132c26481c100db01b403281d5055213240f5406d899e13240bf8b85099205fc5c981d514d601240368307093e47ac2ca901703c101b6264817f03aa29ac02483f3083a01b40f09133099a13245c4897300920c1c310866b03fe056a0bfc049030601b40bf41eb8d7a2caa0f0c0a900ca2ff40e18c8483ab02a426584c903aa05fc5c781ab043607720eac0a903c6012426584c90a521ae42ce88a50ae2429c0e041cf8bbe18da0e0cb8f030704fc0328403081a31aa0bfc13f00ca103c2068c8482fb132c2648c6b17e24d64634413f8092116c09f417397fa31cc17b8c84827f31542ee855f0092199c61741398bba0f3c024413388be2fb2074c1ab075502a622f80488117405402440658092019422f8bc880cb012403287950f864d542298bd880cb01745e8803d17b647045f1806517aa01242948138810715c406f938e80cb2f6c024805d17a200f40938be30a5217648f48bcd0ad61ecc3f18a6f059d017622d804880a7132c264803d0a2e102c988404980a6020c024805d08a22f6202ec053010601745e481c1011601945e5408ba05e0122041c049211240bc228808318f607040328c0a8107012402e908917f10196265847480bb1174024c06503d6022c0e0805d006605cc041804901524dbc63983ff01d1012602e8065006605cc0f580830092022c642812726d631aa074c1c10a363f2c3cc87e30116132c26480a9097a30dc350817f188d020e02e806500660704074808303e23e343e1813f26ca05cc04581c1099e132c09980a918fe0b742378c7307fe15ac1f481e1184e158c9b941338116321463b812705ba31aa041c05d00ca00cc0b981c10a3601dc0f5808b0e621d3c3ca8fcb07720f6c0418133027e073c6428c81024e059c0c1817d18d5073e032805d006601dc0f5808b038202a41ff8c8b00f231cc0b3817d802a46ea09fc08b0382317c0548c668267022c0e08c070152303a041c2db1036020c09940e9811607045fa80a917f901760f580530116070426584c917a23164628869d00ba1f7c074405d80a62f440e0808b18b2314434e81eb0996132402e80e9a366130202ec1c101163164628813f1896014c5e8806503d61f9c3f28757103a0174239817d03b20b7a02ec1c10f864d94627879f01163164628813f189601945f6805d05ba312202ec4cf099a01741e68c550a6e13bc420860305b6192c87c8c0080cb07ac029808b038201945e88c5918a22edc09f80e9189504fe202935080cb07cc0f58469011601946428bbf0466)))) (q (q (ReplayFast.packedGroup 6 0x5840258c2b02e2002c0c5403188b6114422e8153021604cc2098c5300ae00c477f40578b021b0c02b817b1e0d015e817830d1096002e629800b0d3a0e945b3404b88b6114422e815302164234099841318a6144c81781610316002c02b815926f6012c40f8cb30eae408a02bc03b178a04fc80792f08017314c0a48f5900760444114804d0ace122c8ae87b30f92111423283d900ae002c04d813114ce3a620c5cf6302f7178c7938761103e1d5c8118821196d05867ad8031806205247a88f25026300ec16a91a480631a7409880311a2a32d401d8fdc806304c434e80311fba3d3a098c2db05ae376a085c10b026240bc22e8c9502a6116c6298133082605ec0c581ad029204440e181611eb106b61df85150d3a044c72592e91bed062e8178d8f0b0220e41df8d7d02271a742f18567091645743d98f8d10121f243f187ff0c06112422184bd098616143168113041e43f20bdcd871cae3d8c0bd8fd10caa20841688e8b1e06403c6e0417b8e9e3e341f68f5282170efc22d902f08a211740a9810a826716ec03d4131877e054c2334125a2ce13d48bb410b9ca6119c6c18dfd1eb604947af40c19eca04fc7014065910e06ac2a4403f81aa03ec84790e0800f042c2ae800716ba357a003c45102162d744248037000e40bc8b3852f005e00fc71584111c4d00fe4248f0922ce13dc20880651dfd001e8b7803f005e00dc0858b5d205e459c27b80071c5201962f181110a2a00d416d8821188247c43a787550ea205bc0e18f8d0f861c8c4008fe307963ee424481c8800f02c441480071c4900fe5ae88491e1100be0178cf916ba3c2a017c02f205e38b2017c037005e3c1c78590891ac6070c01f8efd080e45cc38e8f8d0f8611447808111185900fe2288f01022200fc78390891ac6070c2928239005e17742f48ff11cf64c0c786806504060abc3aa8cab0e6a01fc098403fa112468c78682af162900de6e881051b9200dc2ee803f2546150c6e583db1f0e32ba01fc0370316374c01f8d33020a372401c8dcf05221e6432d8809058e3184325866501820522082d02f006f373c01f8d33006e37242068d950316374c6e88c610cca041201bc0370bba374201bcdd10316374c6ca803f1a66373c09980371b9a314c6e583a30caa1d3c3ac8519045214942f487a11b52004412c853d04b60a0c0bd8daf231a477c228914882f70c3c7c585691ae213cc1a182b50bc20b146da41339ba2177429285e916ba24fa063c17b069100fe063803e811f1e6c3e5403f807e01c46e8403f835a37240d88d95007e373c6e9840b02921a7409987990f2e202440085b51b5e023c276864b18c237420d8cfef1ba106b68448dd08327028c0268fde820b04148a7418b852a37420c1c28301a5019628c806482c7086c116408f9096082c163808e820b37240a48d950a3a212c105840f020a36bc1a78d7b1b9a20ec04b85670f2e10cc40081b70b1a1a4419641059b92103c6ca81490a3a212c2b48359058e1a44016870f036e281a047c34f2212028444b8507020a0b0c65e89370022058c07f808e82d3094441b86d3062d05764b38cc0823b055c108807f0239050e1e091048167213c34a409d819a3292025c2d70a3a178c9bd848b102e207c3e18757088e1122015c48300f611ec04e81870332085c2ef85d10bba0aa429d81070166012c0a1842506d20f5c015892d0dda0c4c8154143855217442ef847b0a7602cc241807b042e02740c386ab03220664019815d125a082421483130be6115c1fd81a71476050c71e415d813a08040c882170726077a04ec2170906177c2e88033055204540a2847b00f602743ad9053094e4ca40ae80b3002a429409e84290cc205a424b8e430cd624aa059c04d016504f66f6819a813b0aa42ae4033890204f42ec8033055219c43348703090a00a423f8245236e0e4c3a29319102a0acc1764041809a4dac0658481013a06b2019c2a900821c0c2ee8033009a116c065848102e619ca019c2a90aba14ec00a86a90552157438185d90bba04f412291b7019a01040198935035e07641e3826703122bbc130886680670aa429d87030066157400a413d8bba187c19e80410e060aa42348503090201ec2428713011a14ec0658033009a0052015c94b0dfa176415480290ba217cc039804124c60e641c981f9027a43ac361918f03f617fc062834108f600ac54989a104a62a2a015c1830bb2174437e82a9005217cc15480cd0dfa0b2474581b70a763a3400a86150d2211a42de82a507320e4c09e915503be09949788303060215a40158587100a201c3cd878f23820ddc1a2898a8307176437e90a51ee611f40fe86210a69010602082a9005105f6205836280830aa429d8479214a0aa402083d709ea14048468015019a0e4c3348479073228ea0b9c6e90e2601ea031c063085104fe01d813e82c317ec38e917282b7352469d8d91192a361409fc81b0eaa1cd43a787c305b62e9c7d784b31f6904e64d78af915ae08544ac8e408267146c7e5411f8dee01f40a840af918a0aaa00cc043072617c49488019003e0044174837d20e61ae40998139046e0e5408f8c89020a02bc1928297084e01b2057c6b90c4202ba09cc2e906fa457a099c0cd024f0e240684105852609e206fc45b002903462f8821b0e020e7420c82e321de0b0a054c0c70d72) (q (ReplayFast.packedGroup 6 0x3d64d38ab3090627cc56180f508ee2b220b8c051146e120c4ef8173152628c40b882a908ee28e42168a350dea472451941719462120c4ef899d113611dc51a8211152605c47ed8a39085628ca0b9c051090228da0b8c6f5042212420b0d12b20b24c520adc94b048a016408a40798a4e01e481783ac80bf08ac02f41498dc60522093c575047500d61db8034815302a40934109855204220a9c20106b9052e0d581a682931b74177413f8df60bf2099c15f064d04960929078826320541928030824b1764090c483003610ea08ec3931ab9045e0f2848313da05bc04680cd0242045c2158131024a2a1409985dd08ee328c08e86a30d3a3274654839308b602f43b5413382de265a098c1210bb2045a092c42b02de02346538965113611dc6c484bb023a2aea08bc08d0b36250c08b8ca6824316f42af859b1286363208ec9ab158e047456741198d06116208bc9f5135201fc55b405b80b6270c54f4113a15244043614111811a25941c98cf880af1c84132401380260aa4872801305520134241896519e9004e22e8451000a015c0098a87054a40bc02692ff11564754138848680271c2422885d1055216f4009804722ce02347dd807b0ab2068408884f712ba018c7b783fb2292494c1638aaa8223459c3fc807b0ab213dc297888d00c5015e026811708b61204817845d0026114402b884f267a0c2442783af0e0a1d148ee8687050e01d425185111e05015e817845d08b6121402b8b5b026a057202bc04308ba116c8178013090211e4242884f267a015c4b2815c80af2d9c5af8b6314261bcc0ab804321922712009c5d90a563dfc009800f001a00144a98043087610dc2728057129e1b142dc857107f64e2c341887680af14ac021843b090612047bf801108b640bc22e804d0226044402b830d08c24a442cd41138a56010c21d84e51efe004c22d8393131104468148b150b3611849488dbb138a2bf45b28a1302962d4205bc251016d042e371888106560b9c19440879382283c5918b4d010e2d3a01ac9111a8200d46cc41098b6616c492b41058de60414021810102120ce44df8601033904260b789970de604044d0810924ce093c8d7910d0fdd04260b789970de648bc4dc410580861bcc08089b102de265c94d410182f2450207fc6ef104a1a9a078c45d20f2066400340e785363b6a034c5d925a1018e034806281a704041a040cb816a01d2060d08704d60f92014c109005102e6805821d0c3640340ed4097a3ca412a017c105005e1fda026cc610bba14942f481531efe003c29f855b01a6163c02683fb092e1a2479e405b9332268a026c481272100be16d802e80970e947b040418212157400540318c6e0d4c36c4023858e008c425400ba38e002c22881930941002e22d845d08a2471c0db908d0a2613d48179089009a00c4020800b0096395c7b18f5b048237fa025ce8b24923c0a020c45d0082471a018c45d238e00c4020d18f009a00140848041020e032c10e821702e64a62018d08d000a116c22e8451238e00c427c902f009a075c0058205070a012c1c98163126e082a025caf715e212bc57f4031a11a13dc5b0804d21a61b0c7bb807300163fd41028027885201ea005c8c703ae041a002c45b205e001422e8153001601345b0908d0a26009c07884f524a2012c7b28f2d1c0600c472c8843199100c601d8bc51ec1009e0058b61000a11440a98f5c8017002c2958f7f001a004c018802680af02941844031914a00c42eb844e80630da4238850b08c2222a013c031001614ac7bf800f205e11744248c9502a6114422d805700b6025c013851d26f62f1440f8757050a34e2013c1491b1e009c24487372659025e22d902f08ba054c00588490062015c02d81e30a563dfc0068121012e0d2c6b6409782a640bc16d813f1db64bc44288f7304c6429418c8477097221a4399405b83c6016c3fd807480b7016c08c8d2c80b7071403a405783c640bc02b8d451c660f0c6cf40579e4e3d8c28e8dff02222fec6c3403182a611447ad803108a2054c6c1403188ba002c02b80750386071c018815880af11740f1800b006304cc21285d90b3221142cd84710d6e15b2005c15308a200147ae800b08a20014817845b08ba054c01890a5024a3a3464a815b0172368c6648e611c16178c115805b00ae04441d38097082e32b205cc45d205e001422d800b006204940a990a51d1a0302018c153000a363422d902f000a1144005845d02a611940788e5d192a11ec23b80e718a63d5c04b8407091603fc0a480310222070c25085fb16e6286c38e807f017103fe2458407012e178c22187c70f620fac209807a81cf32ec69582db0222178c415879280af314c72640319b220d2c0a4400b800a054c7b0400581e240bc22d845108ba042c026908d09ea4944002800b0062052472d8c530266393c2098405091645743d987e30096235c71b4031800a054c8178e5718a6042c84684f524a20134025845102160014005908d0a26117481783bf0266104c0188cc51b3a210c718404ba48e1a2c07f83d501960334073892c80174234289804d205e116c72a8e510d3a314c0998e470826101408492311c22462c7c687ff1f350016085908d09ea01340059247000900c62028112800b494400280ff0199002e22d845108ba054c08581330826314c2c086c30062) (ReplayFast.packedGroup 6 0x35e06a80d716a9041e5008b31020a2caa016ccf719d600b464d40ffa0ae04fc94c40f5a1c22c5a076cfb307224102001c2d3000503ae2078ec881b725a414a8a6281a704944b440c98c86349a060c671126240a463c40a5802e003c8b540a3a1d619d2016c02d19a900ae36386d10b8900962ec8043086e020c8cc846108d211dc012852926ee47a40da82aa804b020c2ec8043235201cc0528477005610dc8cc80a308c60e4c01240a3844e1bfc1c982ab120e0ac4076863081271204041c5d900a901e656d8b1d13fe26cc59180d50426406426d4005890e0014921402b8322117c4f1802b00ab010c21d402b8b36010c3a584370f16166c1558393036a241c39b401b8c2e17640a64011832200362418011067600347c082a507260cdc19f822100360074015892b213a01544808921246a320c04492570a5e109421088e1236e20f458a405580220cec19f802b066e0e4c0068f8100360074495909d057d00ae0c3833f00360cdc19d8011001a3e0415283930e120884856802b03c60d6c2ec81e300ea184c310809321d621a46308cb1151e2a3425689808057003400d8221020d004623d805504420e4c19d8709066e00347c0801b067e120c00e82b3010641ec03a82a510aa061c85680a30182004403c8c610055030615985cd0baa1a1c015812300f32a4c5578a8e80ab0034110801b030e041a015c98d25e1003600d90ad001900761658afc80231c2415985770105003600d800d00560332006c48301820cdc19f833b00aa091c0a3847b09ea00341eb82a500220e4c384824709f20b0427a864909ee3efc6328079205e006c05e801d08fe01ec236815306c1030619d80550726044a05ecafd037604e202ac33f18c20e4c00882a5066e003412f814700aa116c384833b0036078c241807508fe32c440a821e81471b9c464827c813b10ec23f81ce81232a3c4f68a7f152a041454240838e320af40848a5a80c30f9c6c6405780ae010c4de405780ae2cb40908a0b00c22cec58f807f01d61cf42cf88d480af2cb403a80571696086c8ee8afb01062d340398617046a498c1c48b4516820ce4254829d21de044c15e83e2810701d402b8b4b23ba2bec24080911689015e03a8057168a01cc5a686ef165a048450580611676020c2578043168226f40d58211163e16dc03f8afb0c023e82041c07500ae2d140398b4d00c22cec3168083016a0dac1c2837b15f62c4c300867b01fd020e03a8057168a1c2c0308b4101060e149a08059013a17fc971814f0082265204ec07500ae2d140418a910e160ea458582c700e62d3433c86ef00c22cec0908a0b0c5a055c8958a2701fe20b441183bf0faa1de489d843f22624a24220824f04a2088c572834300862314926408380ae2d140398b4d0cf2018459d862d15f6180407f836f010a2c4a02bc061167618b459681211416015c5a68431168212a40de40578dee0484505821300c22cec596815706fe12d43f7882724aa2bec1c280831616015c84281f702c1020e0908a0b165a0dfc0308b3b0dee1fbc413925515f61f4494283bf0fd61f5c25a821302ae0aec1d48b130dbe0e3404e8b410a1a15840d18b3307c20c54041409d80c22cec0908a0b0dee2cb41bf87ef104e495457d83a90db61f4489d843d242502460908a0b020a2c7a042c16300522512030c06108f6282a030c043137a11e45a58477168a084c92587f10b3e09fc5484057a2261e0498a4025804a1c0436186bf0cfe036c2958060805f120c0429029005e0a9402982e5205e056c154808d002a22bc7de842b0bb225a402b8b14810b0aa4241808d20520a940178053070a0e1c172902f0a620aa43858015115e3fa408b402f805e014615490e4805f00bc241870b035e04540398227054a0aa42ee85d10bb20144009845d08b601040ee91bf08a2087c64a81b725fe01944cb830f02ba1264060803680a340a43858227005e10ac05e85d90bba120c0d7811500e60a94154801500a21e9c0e980330a76258c46e892b1216390c476811103124d22028c2a900a100be1548483019a10ac2ee85d9017a00bc028cf03132e0934133402fa05210ac2ec85dd0552033424182a500261174017805125fe3c0c1278075132e12ec0488405010900be22d902908ba004c2ec85dd0552033421783871e0601d4258802f15ed01460f280510239015e56e89b5164a2c9c040814280a7092c7e3860f0029002e028800b071202d40398a8d09522a3a005c04300a22a54257809d090612043858a9308ee0234377805326820cc42db838501a6052c0d592e3001603244d389f315662ab435090f480a703d40b1848308ee1204549821b023211340d580e90c36091402b8a7f02e2014c22984a101461cac21583931286219a0b8c39304150466377811881eb11dc240814f08ba00a454986ef090603d42848119934e27cc5538ab315920844300807f1f4103d61c991a912d1027604e8a94816b086c0d585090052077a04ec4b5151d014602180510a9a120408b405180a22a3c04e842d05522a1423b848103e902760b884b1013a02d406680f50bb20e4c0df40f58bb210bc22d8968816b05c4258809d086e120c240855f055603b40f384810232120c34186ff07260d040c08907037e18844a8409d934e02d44d38ab3090627cc03f808d01ea10ac240855f0139))) (q (q (ReplayFast.packedGroup 6 0x33ac40288070f361d5c90b8fcd031201c467c405d99d600e428b827b19aa15a47e483810ffe3e2c13a828324b2059c0c440318132015404e805d0132020c2de80190e1201ec15285b101ee08840af809b0336042c06e91c7008a022408c854b026601d4343847b00620c9407a8379027610842e38ad081eb026c1c583c70c4e03d488d40318442057c0cd8133010642c431b8031215e2204174902b1c860ecc7b5811196562cc403e88ff0b522c4207bc0990e12027400d82a520f203dc92c818908b61d1400240f7a4ce0054243845b10a502762ee81208133026424180fc813300bc0e8405d8132191c0b58fbd24ce046c04e870b044e40a407b82e700ba04441a881a4813b026423c809924ce027446d81f900a9027602a809902d6191c08580f701390266090802f0246121c04c845d031e17740c4801a8247048431e845f071d048602a848100aa120c2af80fc8133429411090b120b61b740a485f501320e72025c3a500c2012c2038f56823b0a040dc883c81f7035407d87290e4e1dec3b38168822708447e740938c2e024c36140f78db603da085c01112b903f683c80fc8007145400140f78dca042a03fc07f01ed00360a2800c80630e5c0184111872e0a6409841098d8618840df86ff0d821a0408483fb003e005c19090eb024e248c4bb86ff0d860c842f69029073201c423b8209032e10740b6831f02210426361845b0c82439c039811300ea2d6c0848159025a120c500411380e6471c41e410980ea2d6c1b68b6c8087010c084405b8086016a05ec04301790076021801c813b010c04e40878086021a057c043015d04462348224821b010c23f40fd80860732044c043011103e602182ec81eb11a421c40ef808616aa076c0430a75039e021924c81bf010c35240d988d209ca06bc04301dd034602189a0819b010c4e040c7808626ba054c0431375028e02189b0811b010c4d6408b808626da03ec043136901ae97f8071127a33e202fc873082223a2022d079033201140904053808610da01ec03d0182318201ac39900bd0066035807d054a00643128052803301f400c806b004e117c0634019854a01ac03e8019006a022c099907881170a94035801900fa00d41c3837d034a1abc1038395005e009c37e85d908b60054330845f027a498c03a81ed12d200dc0968a00806b0e54152807d24c601ac37e835b01be01ac30b85d900320e1c152807d005e498c0138691055216f483c845b031e02f401a807510ce1fdc06d803709d625ba03ec06b002201f4045807707260e641548027011a265c051807508be324a051c621004e11a42ec80d111c609740b2408b8c2e01aa03ec62500d717742ec86fd05121b0c1c98389005e01ac7814027804e498c4a540278552033403e802903f6463c2ec86c3015201cc190803311c61a0c0518ff521d618941528077065e4964013407d855219b4066407780220d0200dc043003610ac24182a5011627245588a1901ae084403e80fb0e521cec85580768117006c0218483011628044b289c704223f3c394873b215611dc5b8408b8036120c4ff80431366006c152848308560c3c06b808b1532028410880fb0e521c9c39d87670f6e42ac076408b8422006c21582a501ae00bc198848300fa03ec39487270e761d9c3db85dd0116093c82090ab08ee2d5a045c02f054a010c046842b0bb20e4c0458e8d1f0240bc0678247001e18a41af408b8086023421585d901b2022c1f0840906be40bc20d40d9808610ac01480cd0c3649fc045401b81b2006c008809a8037006c03cc0e71639006e06c804300361214152899700f1036606c84850086265c06c8339008618f415285dd1ffa01e206ccb1d00ea0364073c043136627fc59089970dee054206cc20f008605bc15280d90fe2167c4d98adb01aa043407c40dd82be040c11e86e681b30f4437b8b2081a7010c4d940a18086265a04dc15f000e1d6a045c0f515b501de23b8b7880bf0cc4443403d81ce33fc01e8edb004a3cb402f8f13081e019e021811080bf11740ac803d0162034a01ecd69007a3b6c0128f2d0082036201ec0671db600f40678e350052056401d80251e5a01043348f1300be0eec74b8415229e430c2298ff5058e242414d92f1229217c453840679db6033c01481591e5e01dc033403d807a019e0208f12807b00f402fcedb019e38d40508fc100cd00f601481591e4e3a5c76d80251e5a0e9478e8c43007a0eec3ca87971f1a20048c59175091e12347c5809b0a2e159c8fc91c304ee20c42d2869b01ba3e14045881310161e443b387831f660a3c8a285e700bd0366789840b1e4d034e136834880ef497471a4067804a3cb4021853b109a08e478980fd25e2036479340078226085c02882a90bb2019c00381a90cee01ec3f482551ed610840c2400780ee0144033807b0b62045c15480890226051408a80070bbe1b6482d811d0fd2034a08ec1130b62085c031867708f6052a03bc0670552297462280d280cf0a940898051055201dc56e8b2b136a035415489b5042a03ec2cf87f112ba0e2426d8b30808b044c0c7819500ce01141548117184a09247e3902f0ab2022435284f509f2047482d82e112b904764ae812b0e121744182849b08c5046622e8006822f1214089c2a9011904464da8b1501022a1a084c213042a266a04bc145012d) (ReplayFast.packedGroup 6 0x106400981410212047409a40138c2e1abc03683930062182c32486610025000e24180190d86000c1c980fc80330094241829501f9000e00181d0802f000c02b40158006021a009c003015d0046001822e801f000c50a400d800627a2005c00300a500260018054800f000c51440058e020a22001c0050bb2000c004883d000d002600180070bba00142ec804a800f00240088a01001610ac09a800702ee1cf42cf807d02262c92003c0090726001c03a80030252078a005ca0100fa00340058b2a801b0064598400b80fe2c52003c5dd0006001c09a8ca500120e4c0038135007a17740e38d208013001c0008067000a1764001803900be3c12002c5dd000a10740044005801a001c002800b04cd0016004842b001a001c00185d9001e001420e809708ba116c8f280ff022a0242002c00f001240bc006800725fe10ac2d88003012e177c00282a51155001622d80b30009003e0068013000617646af845d1e0610441a58e02801b003419e80090b62003421087030856001c00185d90672006400882a507320e4c04880a101f215f4071803d002a041c24c801b002e02a45718b090422003a00bc105002e033200dc9fb141e1ed4061401780fe04045748b0d0d921b2c0aa80b6802b2c740698b0113fe2b6c021800f82aa03ea006c015001217742158007001a0044050800f000617640648060801b0024215800c802b0024215800d00121774215841d000e000c2ec82810022003e5978b2b00fa28040bc8e40801b004403c400980120f840068067001e0044500400f80fa2c94108803f01ce2b72006c00900460f8400680d30116034400a808d0c660cc4051400d801a006c58b400d80f61c1c00380090006176400f800f002e029c05585dd032e00341fa931f09ee21b47bf8280801b028400a801f015601ec0038009004600341f08003072600d490f80750196083420d8026803f01ec383800900460fe427f85070aea0cf419884770c91005603d80070012162c00185d90b66007c1fc83f709fe13dc2bc802103de0a041de80e9090601d41c98014803f16cc03d80070012162c00185d9001e007c03785dd0a9e0a047bf84f52492139c072401b87c22a1400d8b010c66039c56d402380460022013c0d1151200fc53e402387c20e641c98011054a00bc2e8801100321c2400680270dc618ec01680370052080446f81b3201646fc011874d0142038401e402f93f22b5c57980c700b6084401f40298032009c37180110c7600b401b8709001a162c1b382f300520fdc01780d7016a18441598905007900be10483230cbe01da016c3f9054e00a600b801f014e22e4104402780221c2400189230aea049c1fc800f014e0294284864f00ea00560508c92801b002402c88ac8017000c06d4009805e01ea003c003000e0024023829b01b605fc0038075022e0144595820f165e4b7c59340098bba3eec83c80030b7a03c4028807b0b6200242ef800b022e0a9400c810b044200c406f8075001a0de40348903022100360228c6d0112494c05e881507f611ac71e80488017004483c40098b62018a003d079001a001a001c00b00060022005c0bf0013177400483990029002602680330016121c0208015004e00a438482a5072604348e380ed005a0d0431d816b001202d40fd808512160312016c00b01da0a9400a833104be471c1c9804d0066056c01380b10bb202d403c802d1d164a5453b80ef11b243045a7402d95262a5437781748017056c2738015072610ac01691c7005207ec30d918f0cfa0a94543800b13b500b600a8393009e00a401691c6809f00541c987070082013401385d9054a471c07680290c3602144858e8d252a3a2c050817d166101368e3800d002b00cc02080150bba177c2ec804d0856153c076818900362c5443c861d11d9013602080150bbe471c01382a5268224e40d7821b03f2076403282b72652121a01cc05f10e6101c77d40378cb238f2016c42b017100862a792bf0541000e00391c6800333d4000804d19d500060018001235233da001c08f19f233cc0008cf7010613641d8869100e6000c64d80db1f4a1e6440487e3098a12f455e81c7091200dc01e90db1982134c66f82e7031a33c42458cef0ae2120c4f183fa8007000467b808300e6471a000c00119f2000c80a805c8003025464d803919e647043cb88010f321f8c404879d0e4a000c02e804f076200b420585170b0224ec41f80211f3613c42de87db19de131c301803d015a0b1c166864b038e337c00084c5023633d496c83dd190e18ac14682c080bb0ec404a802d193633cc28b858119820174035893b1f4a072c2f7879719be0b5c400803d1f360d3c6bd8cee812b00a4001406b99363304035809e80070ec404a8099006e33ac5d9809b007a027464d802d04de000c66f82e511fa091a04dc099006e33ac079809b1935027604c809b9fde33d204cccc119ea01c4675815d0bde33ca016c02d012b33e4047c07119e900b60478cd519d6326c51180950072145c2c088eb10761c3c01680eb0f2a1e5c0cf8f8b017609d406a8742811f326c66a85690b0223ac6758fb712f61e542de8f8b030609d202ecceb0b0223ac64d805d0b7a33d404c8cd5030609d404787648133040c060855e80bb16044758c9b19d60174660891d19aa00e49bc8103007a02644088cf28133)) (q (ReplayFast.packedGroup 4 0x13646308005235202840008393007a001c693800f1a52002c006400f872600f416b82d9059a331c65c8ce5019e40f44a282ea801b46a4693800508be116c65c8d0b1a4204b409791c108164c9a005c6a31a41001e050907900020e4c01e8009000646a400284d918c2349c003800b0d3e0dcc1b78d2913d6004450b4007814241e40008393007a0014004800318c2005c003860106e60dbc694800d0022003a00bcc61001241e4050800323522504693401389020022008c45f02c5002e51580031449001653f8aef018e00142408c61000646a4040800b20f20044693400b8906001657c80c7000a27e400c800513f22be400b86f900b611e49178af4800b1214063801715f2020c57e800b15ee4cec2ff80050025002e00d8075003a2be40638017001640943f8880f0fd61f5c015853907c231841d28af0803b2be40638017001635e4812401b803a004e57c80c7002e002c81287f1101e00442e0400b8026006c005801f09ae007693183370039007e0098af90862007a005c013036e002c57c401b802606dc57c801b0017002c00fcaff096a2bc200dc9f915f2031c00ccafd023e29fa009caf900ea12dc578400b81260e2403a40038006002c01286b92051002e241800300e6189422f847708b6184c310800b01b2471c03886ff20f2) (ReplayFast.packedGroup 2 0x26002424180a118c241e400080251a4e001c69480050012000c1c98331007a1a7c00a4007800a0b1c83c8c610002009402c82f505f60b8c6938cc7007a32e467285190076043c12187550e6a00ec09b81c51a41001683c80090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24797 : (runProg 6 (evenMask 217) (s24797,get4 s24797 0) p24797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h52 h84 h86 h88 h96 h100 h102 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24797 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,Z6195,Z1930,Z1930⟩,⟨Z2978,(R Z7168 u110 110),Z2978,Z2978⟩⟩,⟨⟨Z160,Z4074,Z160,Z160⟩,⟨Z1075,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6691 u52 52) u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3152 127),Z7352,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1334,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1334,Z1334⟩,⟨(R u113 Z2531 113),Z6837,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7677 u28 28),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4648,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1533,(R Z5783 u100 100),Z1533,Z1533⟩,⟨Z2753,(R Z7023 u110 110),Z2753,Z2753⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5047,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2007 104),(R Z6336 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3008 106),Z7226,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4127 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1181 u95 95),(R (R Z5226 u84 84) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2343 u110 110),Z6723,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3196,Z7459,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4312 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1376,Z1376⟩,⟨(R u113 Z2568 113),(R (R Z6878 u52 52) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3376,Z7711,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5863,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R Z7050 u52 52),Z2806,Z2806⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z888,(R (R Z5075 u22 22) u86 86),Z888,Z888⟩,⟨Z2096,(R Z6520 u110 110),Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z7256,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4189 u22 22) u84 84) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1285,(R (R Z5281 u84 84) u102 102),Z1285,Z1285⟩,⟨(R Z2371 u42 42),(R Z6752 u28 28),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3227 u110 110),Z7596,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u106 Z495 106),Z4400,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1444 u84 84),(R (R Z5409 u22 22) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2622 113),Z6907,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7767 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z688,(R (R Z4798 u22 22) u86 86),Z688,Z688⟩,⟨Z1770,(R Z6016 u110 110),Z1770,Z1770⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z7103 u110 110),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4010 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R Z5152 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2182 106),(R Z6588 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3109 108),Z7292,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4240 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,(R (R Z5321 u22 22) u86 86),Z1317,Z1317⟩,⟨(R Z2478 u40 40),Z6808,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R Z7643 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4560 u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1494 u95 95),(R Z5554 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6980 u28 28),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3517,(R (R Z7849 u52 52) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4905 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1871,(R Z6092 u52 52),Z1871,Z1871⟩,⟨Z2912,Z7126,Z2912,Z2912⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4948 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1934,(R Z6220 u110 110),Z1934,Z1934⟩,⟨(R Z2990 u42 42),Z7177,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4088 u102 102),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1145,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1145,Z1145⟩,⟨Z2295,(R Z6700 u110 110),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7385 u52 52),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4284 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1338,(R (R Z5348 u22 22) u86 86),Z1338,Z1338⟩,⟨(R u113 Z2535 113),(R Z6844 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7685 u28 28) u52 52),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z602,Z4696,Z602,Z602⟩,⟨(R u96 Z1542 96),(R Z5803 u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2776 u22 22),(R Z7032 u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5055,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z6435 u110 110),Z2029,Z2029⟩,⟨Z3013,(R (R Z7235 u28 28) u52 52),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z237 65),Z4140,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5231 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2350,Z6730,Z2350,Z2350⟩,⟨Z3201,(R (R Z7574 u28 28) u110 110),Z3201,Z3201⟩⟩,⟨⟨Z459,(R Z4332 u100 100),Z459,Z459⟩,⟨(R Z1389 u95 95),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2572 113),(R Z6882 u52 52),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,(R Z7728 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z647 79),(R Z4781 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5955,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2824 63),(R Z7056 u28 28),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5080 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2108 u42 42),Z6535,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,(R Z7268 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R Z295 u102 102),(R Z4196 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1293,(R Z5298 u84 84),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6762,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7608 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4422,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1465,(R (R Z5414 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6915,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R (R Z7791 u52 52) u110 110),Z3463,Z3463⟩⟩,⟨⟨Z693,(R Z4860 u100 100),Z693,Z693⟩,⟨Z1787,Z6031,Z1787,Z1787⟩,⟨Z2886,(R Z7108 u28 28),Z2886,Z2886⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z973,(R Z5160 u102 102),Z973,Z973⟩,⟨Z2204,Z6607,Z2204,Z2204⟩,⟨(R u108 Z3113 108),(R Z7320 u28 28),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4252 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,(R (R Z5326 u22 22) u86 86),Z1321,Z1321⟩,⟨(R u49 Z2509 49),Z6817,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7650 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4584 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1499 u95 95),Z5577,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2707 49),(R Z6989 u52 52),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3539⟩,⟨⟨(R u15 Z728 15),Z4918,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,Z6107,Z1892,Z1892⟩,⟨(R u49 Z2930 49),(R Z7134 u52 52),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4969 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1944,Z6255,Z1944,Z1944⟩,⟨Z2995,Z7196,Z2995,Z2995⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨(R u88 Z1156 88),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2313,(R Z6708 u52 52),Z2313,Z2313⟩,⟨Z3177,(R Z7423 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4296 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1355,Z1355⟩,⟨(R u113 Z2540 113),Z6848,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7693 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z607 108),Z4724,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2781,Z7036,Z2781,Z2781⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5063 u84 84) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2076 104),(R Z6459 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3030 63),Z7240,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z247,Z4160,Z247,Z247⟩,⟨Z1241,(R (R Z5269 u84 84) u100 100),Z1241,Z1241⟩,⟨Z2357,Z6737,Z2357,Z2357⟩,⟨Z3212,Z7578,Z3212,Z3212⟩⟩,⟨⟨(R Z481 u42 42),Z4360,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u96 Z1421 96),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2576 113),Z6888,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3412,Z7732,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4786 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5979,Z1712,Z1712⟩,⟨(R u127 Z2840 127),Z7072,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R (R Z5085 u22 22) u86 86),Z922,Z922⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6555 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),(R Z7279 u110 110),(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4208 u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1297,(R Z5307 u84 84),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6767 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7627 u52 52) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4462,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1479,(R Z5422 u102 102),Z1479,Z1479⟩,⟨Z2645,Z6960,Z2645,Z2645⟩,⟨Z3491,Z7807,Z3491,Z3491⟩⟩,⟨⟨Z703,(R Z4875 u102 102),Z703,Z703⟩,⟨(R Z1812 u100 100),Z6063,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7115 u28 28) u52 52),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,Z5178,Z1037,Z1037⟩,⟨(R u108 Z2223 108),(R Z6620 u52 52),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3117 108),Z7331,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z353,(R (R Z4260 u22 22) u86 86),Z353,Z353⟩,⟨Z1325,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1325,Z1325⟩,⟨(R u49 Z2518 49),(R Z6823 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7657 u28 28) u52 52),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z567,(R Z4604 u102 102),Z567,Z567⟩,⟨Z1510,(R (R Z5755 u100 100) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2732 113),(R Z6997 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3557⟩,⟨⟨(R u15 Z737 15),(R (R Z4928 u84 84) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z6139,Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z7142 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z5013 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2001 u40 40),(R Z6283 u52 52),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3004,Z7217,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R (R Z5212 u84 84) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2339,Z6718,Z2339,Z2339⟩,⟨Z3189,Z7443,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4304 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1369,Z1369⟩,⟨(R u49 Z2548 49),(R Z6860 u52 52),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R Z7702 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z611 108),Z4737,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5825,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7043,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z5070 u84 84),Z864,Z864⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6491 u28 28),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3049 127),Z7249,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z269,Z4176,Z269,Z269⟩,⟨Z1260,(R (R Z5275 u84 84) u100 100),Z1260,Z1260⟩,⟨Z2364,(R Z6745 u52 52),Z2364,Z2364⟩,⟨Z3221,Z7586,Z3221,Z3221⟩⟩,⟨⟨(R Z485 u42 42),Z4376,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u96 Z1427 96),(R (R Z5403 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2606 49),(R Z6898 u52 52),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3432,Z7746,Z3432,Z3432⟩⟩,⟨⟨Z676,(R (R Z4793 u22 22) u86 86),Z676,Z676⟩,⟨(R Z1736 u42 42),Z5995,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2852 127),Z7097,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3994,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z940,(R Z5106 u102 102),Z940,Z940⟩,⟨(R u106 Z2172 106),Z6563,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,(R Z7288 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4220 u84 84) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R (R Z5314 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2454,Z6785,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R (R Z7639 u28 28) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1483,(R Z5522 u100 100),Z1483,Z1483⟩,⟨(R Z2695 u84 84),(R Z6974 u28 28),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,(R Z7816 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z714,Z4894,Z714,Z714⟩,⟨Z1817,Z6079,Z1817,Z1817⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7120,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3735⟩⟩,⟨⟨⟨Z150,(R (R Z4060 u22 22) u86 86),Z150,Z150⟩,⟨(R Z1070 u86 86),Z5186,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6660 u110 110),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7340 u28 28) u52 52),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4268 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1329,(R (R Z5336 u22 22) u86 86),Z1329,Z1329⟩,⟨(R u113 Z2527 113),(R Z6828 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R (R Z7664 u28 28) u52 52),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4628,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u96 Z1527 96),(R Z5762 u100 100),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2743 113),(R Z7006 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3572⟩,⟨⟨(R u79 Z743 79),(R (R Z4938 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z6159 u52 52),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),Z7150,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z4944 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,Z6199,Z1931,Z1931⟩,⟨(R Z2986 u42 42),(R Z7170 u52 52),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z161,Z4076,Z161,Z161⟩,⟨Z1129,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6692 u52 52) u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7359 u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1335,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1335,Z1335⟩,⟨(R u113 Z2532 113),Z6838,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7682 u28 28) u52 52) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨Z1536,(R Z5790 u102 102),Z1536,Z1536⟩,⟨Z2767,(R Z7024 u52 52),Z2767,Z2767⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5050,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2009 104),(R Z6339 u52 52),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3009,(R Z7227 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4128 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5227 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2344 u110 110),(R Z6727 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3197,(R Z7486 u52 52),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),Z4316,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1377,Z1377⟩,⟨(R u113 Z2569 113),(R Z6879 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7719 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),(R Z4770 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),Z7051,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3911 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z889 u22 22),(R (R Z5076 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2104 u42 42),(R Z6521 u52 52),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7262 u52 52),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z275,(R (R (R Z4190 u22 22) u84 84) u86 86),Z275,Z275⟩,⟨Z1286,(R Z5287 u84 84),Z1286,Z1286⟩,⟨(R Z2373 u42 42),Z6753,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3228 u110 110),(R Z7601 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z497,Z4404,Z497,Z497⟩,⟨Z1447,(R (R Z5411 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2623 113),Z6909,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R Z7772 u110 110),Z3455,Z3455⟩⟩,⟨⟨Z689,(R Z4816 u100 100),Z689,Z689⟩,⟨Z1773,(R Z6019 u52 52),Z1773,Z1773⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7104 u52 52),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R Z5156 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6591 u52 52),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3110,Z7296,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z335 79),(R Z4244 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1318,(R (R Z5323 u22 22) u86 86),Z1318,Z1318⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6814 u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z7644 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4568 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u95 95),(R Z5555 u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2700,(R Z6981 u28 28),Z2700,Z2700⟩,⟨Z3521,(R (R Z7850 u52 52) u110 110),Z3521,Z3521⟩⟩,⟨⟨(R Z722 u110 110),(R Z4912 u102 102),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1873,Z6095,Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z7127,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z4949 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,(R Z6223 u52 52),Z1941,Z1941⟩,⟨(R Z2991 u42 42),Z7186,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4092,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,(R Z6703 u52 52),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z7392 u52 52) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4290 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1339,(R (R Z5349 u22 22) u86 86),Z1339,Z1339⟩,⟨(R u113 Z2536 113),(R Z6845 u52 52),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7686 u28 28) u52 52),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z603,Z4704,Z603,Z603⟩,⟨(R Z1551 u86 86),(R Z5804 u102 102),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2777 u22 22),(R Z7033 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z5056,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2064 104),(R Z6436 u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3018,(R Z7236 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4144,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5234 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2351,Z6731,Z2351,Z2351⟩,⟨Z3203,(R (R Z7575 u28 28) u52 52),Z3203,Z3203⟩⟩,⟨⟨Z460,(R Z4336 u102 102),Z460,Z460⟩,⟨(R Z1390 u95 95),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2573 113),Z6883,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7729 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5959,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),Z7057,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z914 u84 84),(R (R Z5082 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u106 Z2110 106),Z6539,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,(R Z7269 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4200 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1294,(R Z5299 u84 84),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6763,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z7611,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z502,Z4424,Z502,Z502⟩,⟨Z1470,(R (R Z5415 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2634 113),(R Z6920 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7794 u52 52),Z3465,Z3465⟩⟩,⟨⟨Z694,(R Z4870 u102 102),Z694,Z694⟩,⟨Z1789,Z6035,Z1789,Z1789⟩,⟨(R u104 Z2888 104),(R Z7109 u28 28),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5161 u102 102),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R Z2212 u44 44),(R Z6615 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),Z7321,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4254 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1322,(R (R Z5327 u22 22) u86 86),Z1322,Z1322⟩,⟨(R u49 Z2510 49),(R Z6819 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z7651 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4588 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z5643,Z1500,Z1500⟩,⟨(R u49 Z2719 49),Z6990,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3540⟩,⟨⟨(R u15 Z730 15),Z4919,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1893,Z6125,Z1893,Z1893⟩,⟨(R u49 Z2932 49),Z7135,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4970 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,Z6271,Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z7199 u52 52),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z195 1),Z4112,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2318,Z6713,Z2318,Z2318⟩,⟨Z3182,(R (R Z7431 u28 28) u52 52),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4298 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,(R (R Z5360 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2541,(R Z6852 u110 110),Z2541,Z2541⟩,⟨Z3321,(R Z7694 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z608,Z4728,Z608,Z608⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5811 u102 102),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2790,Z7040,Z2790,Z2790⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5065 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z6480 u28 28) u110 110),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u63 Z3036 63),(R Z7244 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z256,Z4168,Z256,Z256⟩,⟨Z1242,(R (R Z5272 u84 84) u100 100),Z1242,Z1242⟩,⟨Z2358,Z6740,Z2358,Z2358⟩,⟨Z3214,Z7580,Z3214,Z3214⟩⟩,⟨⟨(R Z482 u42 42),Z4364,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1423,(R (R Z5394 u22 22) u86 86),Z1423,Z1423⟩,⟨(R u113 Z2577 113),(R Z6889 u28 28),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3417,Z7733,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1724,(R Z5981 u28 28),Z1724,Z1724⟩,⟨(R u127 Z2841 127),(R Z7078 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3986 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R (R Z5086 u22 22) u86 86),Z924,Z924⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6556 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),(R Z7280 u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩⟩,⟨⟨Z300,(R (R Z4214 u84 84) u100 100),Z300,Z300⟩,⟨Z1298,(R Z5308 u84 84),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6776 u52 52),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7629 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z506,Z4468,Z506,Z506⟩,⟨Z1480,(R (R Z5464 u100 100) u102 102),Z1480,Z1480⟩,⟨Z2678,Z6970,Z2678,Z2678⟩,⟨Z3493,(R (R Z7812 u52 52) u110 110),Z3493,Z3493⟩⟩,⟨⟨Z705,Z4877,Z705,Z705⟩,⟨(R Z1813 u100 100),Z6064,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u104 Z2897 104),(R Z7116 u28 28),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z5180,Z1038,Z1038⟩,⟨(R u108 Z2224 108),Z6623,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3119,(R Z7333 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4262 u22 22) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1326,(R (R Z5332 u22 22) u86 86),Z1326,Z1326⟩,⟨(R u49 Z2524 49),(R (R Z6825 u28 28) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7658 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4606 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1519,(R (R Z5756 u100 100) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2733 113),(R Z6998 u52 52),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3559⟩,⟨⟨(R u15 Z739 15),(R Z4932 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,(R Z6153 u110 110),Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z7144,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5024 u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2002 u40 40),Z6287,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3005 106),Z7218,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),(R Z5214 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2340,(R Z6719 u28 28),Z2340,Z2340⟩,⟨Z3191,(R Z7450 u52 52),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4306 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1370,Z1370⟩,⟨(R u49 Z2549 49),Z6861,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7708 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z612,(R Z4741 u100 100),Z612,Z612⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5827,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7044,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z878,(R Z5072 u84 84),Z878,Z878⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6495,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z3050 127),(R Z7253 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4180,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1262,(R (R Z5276 u84 84) u100 100),Z1262,Z1262⟩,⟨Z2368,Z6746,Z2368,Z2368⟩,⟨(R Z3224 u110 110),Z7587,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4384 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u96 Z1432 96),(R (R Z5405 u22 22) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2608 49),Z6899,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,(R (R Z7763 u52 52) u110 110),Z3434,Z3434⟩⟩,⟨⟨Z677,(R (R Z4795 u22 22) u86 86),Z677,Z677⟩,⟨(R Z1737 u42 42),Z5999,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2855,Z7098,Z2855,Z2855⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,Z5110,Z941,Z941⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6564,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7289 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4224 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1308,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1308,Z1308⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6790 u52 52),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7640 u28 28) u52 52),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4506,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1491,(R (R Z5542 u100 100) u102 102),Z1491,Z1491⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6976 u28 28),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3505,(R (R Z7837 u52 52) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z718,Z4897,Z718,Z718⟩,⟨Z1822,(R Z6087 u110 110),Z1822,Z1822⟩,⟨(R u104 Z2902 104),Z7122,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3737⟩⟩,⟨⟨⟨Z155,Z4064,Z155,Z155⟩,⟨(R Z1071 u86 86),Z5189,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6663 u52 52),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3128 63),(R Z7342 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4274 u22 22) u86 86) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1330,(R (R Z5337 u22 22) u86 86),Z1330,Z1330⟩,⟨(R u113 Z2528 113),Z6829,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7665 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4632,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u96 Z1529 96),(R Z5776 u100 100),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2744 113),(R Z7012 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3575⟩,⟨⟨(R u79 Z744 79),(R (R Z4939 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R Z6160 u52 52),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7159 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4946 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,Z6211,Z1932,Z1932⟩,⟨(R Z2988 u42 42),(R Z7171 u52 52),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4084 u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1141,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6695 u110 110),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3154 127),(R Z7367 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1336,(R (R Z5344 u22 22) u86 86),Z1336,Z1336⟩,⟨(R u113 Z2533 113),Z6839,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7683 u28 28) u110 110),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4688,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1538 96),(R Z5792 u102 102),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2774,Z7025,Z2774,Z2774⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z5052,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2010 104),(R Z6340 u52 52),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3010 106),(R Z7232 u28 28),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5229 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2345 u110 110),(R Z6728 u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3198,(R Z7567 u28 28),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),Z4320,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2570 113),(R Z6880 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7722,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4775 u84 84) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5865,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),Z7052,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5078 u22 22) u86 86) u100 100),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2105 u42 42),(R Z6524 u52 52),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),Z7264,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z284,(R (R (R Z4191 u22 22) u84 84) u86 86),Z284,Z284⟩,⟨Z1287,(R Z5289 u84 84),Z1287,Z1287⟩,⟨(R Z2374 u42 42),Z6756,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3229 u110 110),(R Z7602 u52 52),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u106 Z498 106),Z4408,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1452,(R (R Z5412 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z6913 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7773 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z690,(R Z4817 u102 102),Z690,Z690⟩,⟨Z1774,(R Z6020 u52 52),Z1774,Z1774⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z7106,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4016 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R Z5157 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2189,(R Z6592 u52 52),Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R Z7304 u52 52),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4246 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1319,(R (R Z5324 u22 22) u86 86),Z1319,Z1319⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6815 u52 52),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),(R (R Z7648 u28 28) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4572 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u95 95),(R Z5556 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2701 49),Z6982,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3524,(R Z7852 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z723 u110 110),Z4916,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1879,Z6096,Z1879,Z1879⟩,⟨(R u49 Z2921 49),Z7129,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z4950 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R Z6224 u52 52),Z1942,Z1942⟩,⟨Z2992,Z7187,Z2992,Z2992⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4098,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1153 u24 24),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2303,(R Z6704 u52 52),Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z7395 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,(R (R Z4292 u22 22) u86 86),Z406,Z406⟩,⟨Z1340,(R (R Z5351 u22 22) u86 86),Z1340,Z1340⟩,⟨(R u113 Z2537 113),Z6846,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7687 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z604 108),Z4708,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u22 22),(R Z7034 u52 52),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2065 104),(R Z6440 u52 52),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),(R Z7237 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4152 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z5242 u84 84),Z1235,Z1235⟩,⟨Z2352,Z6735,Z2352,Z2352⟩,⟨Z3208,(R Z7576 u28 28),Z3208,Z3208⟩⟩,⟨⟨Z471,Z4352,Z471,Z471⟩,⟨(R Z1392 u95 95),(R (R (R Z5387 u22 22) u86 86) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2574 113),Z6884,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3397,(R Z7730 u52 52),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4784 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5963,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7065 u52 52),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u86 86),(R (R Z5083 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z2115 106),Z6540,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3092 u44 44) u52 52),Z7270,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4204 u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1295,(R Z5300 u84 84),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6764,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7619 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4432 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1471,(R (R Z5416 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u113 Z2635 113),Z6921,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7795 u52 52),Z3467,Z3467⟩⟩,⟨⟨Z695,(R Z4871 u102 102),Z695,Z695⟩,⟨Z1791,Z6043,Z1791,Z1791⟩,⟨(R u88 Z2889 88),(R Z7110 u28 28),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5164 u102 102),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R Z2214 u44 44),(R Z6616 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3115,Z7322,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4256 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1323,(R (R Z5328 u22 22) u86 86),Z1323,Z1323⟩,⟨(R u49 Z2511 49),(R Z6820 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7652 u28 28),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z562,(R Z4592 u102 102),Z562,Z562⟩,⟨Z1506,(R (R Z5663 u100 100) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2727 113),Z6991,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3542⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1894,Z6131,Z1894,Z1894⟩,⟨(R u113 Z2940 113),Z7136,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4999,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,(R Z6279 u110 110),Z1989,Z1989⟩,⟨Z3002,(R Z7215 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z200 1),Z4114,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2319,Z6714,Z2319,Z2319⟩,⟨Z3186,(R Z7433 u28 28),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4300 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2546 49),Z6857,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,Z7695,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z609 108),Z4732,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5813 u102 102),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2800 u102 102),(R Z7041 u28 28),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5067 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z6484 u28 28) u52 52),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7245 u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z262,Z4169,Z262,Z262⟩,⟨Z1248,(R (R Z5273 u84 84) u100 100),Z1248,Z1248⟩,⟨Z2362,Z6742,Z2362,Z2362⟩,⟨Z3216,(R Z7584 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R Z483 u42 42),Z4368,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1424,(R (R Z5395 u22 22) u86 86),Z1424,Z1424⟩,⟨Z2593,Z6891,Z2593,Z2593⟩,⟨Z3418,(R Z7744 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z669,(R (R (R Z4790 u22 22) u86 86) u102 102),Z669,Z669⟩,⟨(R Z1733 u42 42),(R Z5983 u28 28),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 Z2846 127),(R Z7095 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3670⟩⟩,⟨⟨⟨Z87,(R (R Z3988 u22 22) u86 86),Z87,Z87⟩,⟨Z926,(R (R Z5087 u22 22) u86 86),Z926,Z926⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6559 u52 52),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u52 52),Z7282,(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R (R Z3097 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4216 u84 84) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,(R Z5309 u84 84),Z1305,Z1305⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6781 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7630 u52 52),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4476 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,(R Z5465 u100 100),Z1481,Z1481⟩,⟨Z2684,(R Z6971 u28 28),Z2684,Z2684⟩,⟨Z3495,(R Z7813 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z708,Z4891,Z708,Z708⟩,⟨(R Z1814 u100 100),Z6071,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u88 Z2898 88),(R Z7117 u28 28),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3722⟩⟩,⟨⟨⟨Z139,(R Z4056 u84 84),Z139,Z139⟩,⟨(R Z1046 u22 22),Z5182,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2241,Z6624,Z2241,Z2241⟩,⟨Z3124,(R Z7334 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4264 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1327,(R (R Z5334 u22 22) u86 86),Z1327,Z1327⟩,⟨(R u113 Z2525 113),(R (R Z6826 u28 28) u52 52),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7659 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4616 u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5758 u100 100) u102 102),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u113 Z2738 113),Z6999,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3560⟩,⟨⟨(R u15 Z741 15),(R Z4934 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R Z6155 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7148 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z5028 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2004 104),Z6311,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3006,(R Z7223 u110 110),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4125 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,(R Z5222 u84 84),Z1171,Z1171⟩,⟨Z2341,Z6720,Z2341,Z2341⟩,⟨Z3194,Z7451,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4308 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1371,Z1371⟩,⟨(R u49 Z2550 49),(R Z6870 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,(R Z7709 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4751 u84 84),Z618,Z618⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5828,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7045,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,(R (R Z5073 u22 22) u86 86),Z879,Z879⟩,⟨Z2083,Z6499,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z7254 u52 52),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4184,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1282,(R (R Z5277 u84 84) u102 102),Z1282,Z1282⟩,⟨(R Z2369 u42 42),Z6747,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3225,(R Z7593 u110 110),Z3225,Z3225⟩⟩,⟨⟨Z491,(R Z4388 u102 102),Z491,Z491⟩,⟨(R u96 Z1433 96),(R (R Z5406 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2610 49),(R Z6905 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,(R Z7764 u110 110),Z3436,Z3436⟩⟩,⟨⟨Z678,(R (R Z4796 u22 22) u86 86),Z678,Z678⟩,⟨(R (R Z1761 u100 100) u102 102),Z6007,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2859,Z7099,Z2859,Z2859⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z963,(R Z5128 u100 100),Z963,Z963⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6579,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3106,(R Z7290 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),(R Z4232 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1315,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1315,Z1315⟩,⟨(R (R Z2476 u40 40) u44 44),Z6791,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z7641 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4508,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1492,(R Z5550 u100 100),Z1492,Z1492⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6978 u28 28) u110 110),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3508,(R Z7840 u52 52),Z3508,Z3508⟩⟩,⟨⟨(R Z719 u110 110),Z4900,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6088 u110 110),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7124 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3741⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,⟨(R Z1072 u86 86),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2274 108),(R Z6664 u52 52),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),(R Z7349 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4276 u22 22) u86 86) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1331,(R (R Z5338 u22 22) u86 86),Z1331,Z1331⟩,⟨(R u113 Z2529 113),(R Z6835 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z7666 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z593,Z4636,Z593,Z593⟩,⟨(R u96 Z1530 96),(R Z5778 u100 100),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2745 113),(R Z7013 u52 52),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3577⟩,⟨⟨(R u79 Z746 79),(R (R Z4940 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z6163,Z1923,Z1923⟩,⟨Z2961,(R Z7160 u52 52),Z2961,Z2961⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R (R Z4947 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,(R Z6219 u110 110),Z1933,Z1933⟩,⟨(R Z2989 u42 42),Z7175,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4086 u102 102),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1142,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1142,Z1142⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6696 u110 110),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3162 127),(R Z7374 u52 52),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4282 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1337,(R (R Z5346 u22 22) u86 86),Z1337,Z1337⟩,⟨(R u113 Z2534 113),Z6840,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R (R Z7684 u28 28) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4692,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1539 96),(R Z5802 u102 102),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2775 u22 22),(R (R Z7031 u52 52) u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5053,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2013 104),Z6343,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z3011 106),(R (R Z7234 u28 28) u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5230 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2347,Z6729,Z2347,Z2347⟩,⟨Z3200,(R Z7568 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z452 65),Z4324,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1388 u95 95),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2571 113),(R Z6881 u52 52),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3392,(R (R Z7727 u52 52) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z646 79),(R Z4779 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5942 u52 52),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),Z7055,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2107 u42 42),Z6527,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),Z7266,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4192 u22 22) u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1288,(R Z5291 u84 84),Z1288,Z1288⟩,⟨Z2401,(R Z6761 u52 52),Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7604,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4412,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1456,(R (R Z5413 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u113 Z2632 113),(R Z6914 u52 52),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7784 u52 52),Z3460,Z3460⟩⟩,⟨⟨Z691,(R (R Z4859 u100 100) u102 102),Z691,Z691⟩,⟨Z1785,Z6023,Z1785,Z1785⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z7107 u28 28),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R Z5159 u102 102),Z969,Z969⟩,⟨Z2203,Z6595,Z2203,Z2203⟩,⟨Z3112,Z7305,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z341 79),(R Z4248 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1320,(R (R Z5325 u22 22) u86 86),Z1320,Z1320⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6816,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3255 127),(R (R Z7649 u28 28) u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4580 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u95 95),(R Z5558 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2706 49),Z6983,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3536⟩,⟨⟨(R u15 Z727 15),Z4917,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1880,Z6103,Z1880,Z1880⟩,⟨(R u49 Z2927 49),(R Z7133 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z4951 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,Z6227,Z1943,Z1943⟩,⟨(R u106 Z2994 106),Z7191,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4100,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2304,(R Z6707 u52 52),Z2304,Z2304⟩,⟨Z3175,(R Z7396 u52 52),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4294 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1341,Z1341⟩,⟨(R u113 Z2538 113),Z6847,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z7689,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z606 108),Z4720,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2779 u22 22),(R Z7035 u52 52),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),(R Z6455 u28 28),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),Z7238,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,(R Z4156 u102 102),Z244,Z244⟩,⟨Z1236,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1236,Z1236⟩,⟨Z2356,(R Z6736 u28 28),Z2356,Z2356⟩,⟨Z3210,(R Z7577 u28 28),Z3210,Z3210⟩⟩,⟨⟨Z473,Z4356,Z473,Z473⟩,⟨(R Z1393 u95 95),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2575 113),Z6886,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R Z7731 u52 52),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4785 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5967,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7070 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5084 u22 22) u86 86),Z917,Z917⟩,⟨Z2135,Z6547,Z2135,Z2135⟩,⟨(R (R Z3094 u28 28) u44 44),Z7271,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4206 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1296,(R Z5302 u84 84),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6766,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7620 u52 52),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4452,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1478,(R (R Z5417 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2636 113),(R Z6929 u52 52),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R Z7805 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z702,(R Z4872 u102 102),Z702,Z702⟩,⟨Z1809,Z6059,Z1809,Z1809⟩,⟨(R u104 Z2891 104),(R (R Z7114 u28 28) u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5167,Z1023,Z1023⟩,⟨(R u108 Z2217 108),(R Z6619 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),(R Z7329 u52 52),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z349,(R (R Z4258 u22 22) u86 86),Z349,Z349⟩,⟨Z1324,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1324,Z1324⟩,⟨(R u49 Z2515 49),(R Z6821 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7656 u28 28) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z565,(R Z4600 u102 102),Z565,Z565⟩,⟨Z1507,(R Z5671 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2731 113),Z6993,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3553⟩,⟨⟨(R u15 Z735 15),(R Z4923 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,Z6135,Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R Z7141 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z5000,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1990,(R Z6280 u110 110),Z1990,Z1990⟩,⟨(R u106 Z3003 106),Z7216,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z201 1),Z4116,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R Z5208 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2338,Z6716,Z2338,Z2338⟩,⟨Z3188,(R Z7441 u52 52),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4302 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5374 u22 22) u86 86) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2547 49),(R Z6859 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7696,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4735 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5824,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2801 u86 86),Z7042,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5069 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6487 u28 28),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3045 127),Z7247,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4172,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1259,(R (R Z5274 u84 84) u100 100),Z1259,Z1259⟩,⟨Z2363,(R Z6744 u110 110),Z2363,Z2363⟩,⟨Z3218,(R Z7585 u52 52),Z3218,Z3218⟩⟩,⟨⟨(R Z484 u42 42),Z4372,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u96 Z1426 96),(R (R Z5396 u22 22) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2594,Z6893,Z2594,Z2594⟩,⟨Z3420,(R Z7745 u52 52),Z3420,Z3420⟩⟩,⟨⟨Z671,(R (R Z4791 u22 22) u86 86),Z671,Z671⟩,⟨Z1735,Z5991,Z1735,Z1735⟩,⟨(R u127 Z2849 127),Z7096,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨Z937,(R Z5105 u100 100),Z937,Z937⟩,⟨(R u106 Z2170 106),(R Z6560 u52 52),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3100 108),(R (R Z7287 u52 52) u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4218 u84 84) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,(R (R Z5313 u22 22) u86 86),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6783,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7631 u52 52),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4492,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,(R Z5467 u100 100),Z1482,Z1482⟩,⟨(R Z2694 u100 100),(R Z6972 u28 28),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3496,(R Z7815 u52 52),Z3496,Z3496⟩⟩,⟨⟨Z711,Z4893,Z711,Z711⟩,⟨(R Z1815 u100 100),Z6072,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u88 Z2900 88),Z7119,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R Z4058 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1048 u22 22),Z5183,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6659 u110 110),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3125 63),(R (R Z7339 u28 28) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4266 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1328,(R (R Z5335 u22 22) u86 86),Z1328,Z1328⟩,⟨(R u113 Z2526 113),(R Z6827 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z7663 u28 28) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4620 u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1524 u22 22) u32 32),(R (R Z5759 u100 100) u102 102),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u113 Z2739 113),(R Z7005 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3561⟩,⟨⟨(R u79 Z742 79),(R (R Z4937 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R Z6156 u110 110),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),(R Z7149 u52 52),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z5030,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2006 104),(R Z6335 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3007 106),(R Z7224 u52 52),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4126 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,(R (R Z5225 u84 84) u100 100),Z1174,Z1174⟩,⟨(R Z2342 u110 110),Z6721,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3195,(R Z7458 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4310 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1375,Z1375⟩,⟨(R u49 Z2551 49),(R Z6871 u52 52),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,Z7710,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4752 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,Z5853,Z1659,Z1659⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7049 u110 110),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u22 22),(R (R Z5074 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2095,(R Z6519 u110 110),Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z7255,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4188,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1283,(R (R Z5279 u84 84) u102 102),Z1283,Z1283⟩,⟨(R Z2370 u42 42),Z6751,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3226 u110 110),(R Z7594 u52 52),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 Z492 106),Z4392,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u96 Z1439 96),(R (R Z5408 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2621 113),Z6906,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R Z7766 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z679,(R (R Z4797 u22 22) u86 86),Z679,Z679⟩,⟨Z1765,(R Z6015 u110 110),Z1765,Z1765⟩,⟨(R (R Z2880 u40 40) u52 52),Z7101,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z964 u84 84),(R (R Z5148 u100 100) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6587 u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3107 108),(R Z7291 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4236 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1316,(R (R Z5319 u22 22) u86 86),Z1316,Z1316⟩,⟨(R Z2477 u44 44),(R Z6806 u28 28),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7642 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4556 u100 100) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1493,(R Z5553 u102 102),Z1493,Z1493⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6979 u28 28) u52 52),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3510,(R Z7841 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R Z720 u110 110),(R Z4904 u84 84),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6091 u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7125 u52 52),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3742⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,⟨(R Z1074 u86 86),(R (R (R Z5194 u22 22) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2275 108),Z6667,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),(R Z7350 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1332,(R (R Z5339 u22 22) u86 86),Z1332,Z1332⟩,⟨(R u113 Z2530 113),(R Z6836 u52 52),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R Z7674 u28 28) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z594,Z4644,Z594,Z594⟩,⟨Z1532,(R Z5779 u100 100),Z1532,Z1532⟩,⟨Z2750,Z7014,Z2750,Z2750⟩,Z3578⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,Z6171,Z1929,Z1929⟩,⟨Z2965,(R (R Z7167 u52 52) u110 110),Z2965,Z2965⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24797 ok24797)
