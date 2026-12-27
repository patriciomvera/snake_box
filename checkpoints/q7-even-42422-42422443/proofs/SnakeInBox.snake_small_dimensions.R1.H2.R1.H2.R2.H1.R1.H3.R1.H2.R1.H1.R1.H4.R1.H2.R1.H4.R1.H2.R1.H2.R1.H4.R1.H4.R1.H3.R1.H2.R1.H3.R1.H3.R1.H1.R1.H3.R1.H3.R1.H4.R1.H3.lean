import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s30006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 8117459196424061763622) (lf 57349)) (node (lf 4362346525) (lf 109960827142160) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 981897981886939214) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679219) (lf 990907379560972370) (lf 7852679219) (lf 7852679219))) (node (node (lf 1188959098322862084) (lf 107212048072720) (lf 7748542346939895201862) (lf 1188959098322862084)) (node (lf 1053937981793255562) (lf 138551887888408) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 666607515869544456) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315055288) (lf 8117459179931387346952) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731940489) (lf 837765199141748782) (lf 9731940489) (lf 9731940489)) (node (lf 16443023509) (lf 9150666010240467468316) (lf 16443023509) (lf 16443023509)) (node (lf 121510733373595) (lf 882810540257738772) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067521) (lf 7453331359479384997900) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 1116988373153251374) (lf 68723839311931) (lf 68723839311931)) (node (lf 2007269) (lf 882810542271004722) (lf 2007269) (lf 2007269)) (node (lf 3244331) (lf 7969876226739257507860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3342691) (lf 9002983983354093436978) (lf 1597575)) (node (lf 1368227) (lf 9298140877041540218896) (lf 1368227) (lf 1368227)) (node (lf 58829174300683) (lf 1117024662405972080) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727597867093) (lf 134153237332072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 80396297311661228071944203) (lf 113260637044760) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11745452175) (lf 864776894657429532) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076821) (lf 909801897895477256) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315707) (lf 7231790286609372577804) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 837769590745808950) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 927843783054671916) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 860278799299035172) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 7748542315054057996300) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 1080983770423492698) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 1117002670965456950) (lf 16980123837) (lf 16980123837)) (node (lf 1108016365720617126) (lf 972882535221231672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506487) (lf 9003001981259928535060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 8117477220718175928376) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 5637505048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 761925) (lf 981902372551442516) (lf 761925) (lf 761925)) (node (lf 8121147447) (lf 6272559592575707807752) (lf 8121147447) (lf 8121147447))) (node (node (lf 3020136461) (lf 109964250284060) (lf 3020136461) (lf 3020136461)) (node (lf 63225878470707) (lf 7896044218846057807900) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 860278797688422412) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719069) (lf 738667311682322444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677910023) (lf 1135009371618508858) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058732695576) (lf 131954818023468) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 14765719712) (lf 105014367158308) (lf 14765719712) (lf 14765719712)) (node (lf 3178773) (lf 7231862348601457147924) (lf 3178773) (lf 3178773))) (node (node (lf 121508719763613) (lf 702640709660016656) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 1080973874214862906) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 909834889686761540) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 7969840206738331500580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 9002983988851651575868) (lf 4764852231)) (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 130855776862350) (lf 9298276037806919712880) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528306077753) (lf 8117306057544056471560) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 100060054863916) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 927827290783072284) (lf 16443187379) (lf 16443187379)) (node (lf 1549304248486510676) (lf 972882532268441612) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 974943) (lf 6789203536828359393292) (lf 974943) (lf 974943))) (node (node (lf 31338296188949) (lf 113263121031246) (lf 31338296188949) (lf 31338296188949)) (node (lf 94905178124558541550665754) (lf 1135043453861691436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1098983323579875366) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 7305739396888977145876) (lf 3440927) (lf 3440927))) (node (node (lf 778255) (lf 1134986279256424464) (lf 778255) (lf 778255)) (node (lf 109964384813188) (lf 927847081992372288) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175194347) (lf 972886383981690950) (lf 16175194347) (lf 16175194347)) (node (lf 3211601) (lf 990882084955062308) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3293529) (lf 7969822195638356869162) (lf 548869)) (node (lf 10805813393) (lf 927820693713305616) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125765) (lf 117661166649428) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846332147) (lf 1098993770618060882) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731907719) (lf 1080971122617221136) (lf 1098989367538286666) (lf 9731907719)) (node (lf 24741897609229) (lf 1117005965339246616) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 738665112055087112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 8117513223126915891208) (lf 8389615723) (lf 8389615723))) (node (node (lf 1204243) (lf 109962841055278) (lf 1204243) (lf 1204243)) (node (lf 1098979476094877844) (lf 95663149137964) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1126020867820241098) (lf 909832138022010900) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249050873) (lf 846753702739410956) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 119859854393428) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 9150422830154240180278) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369543845) (lf 909824987639660594) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 9002902902068126203924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3342697) (lf 7453331383668640809016) (lf 1335443)) (node (lf 1315075282931302404) (lf 837755296490422296) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129206509461643) (lf 981897974504915022) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936101522781798484) (lf 6124949611188743929864) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624254603) (lf 119857706909720) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 963856087935975452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 972852292678778888) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 666609717644263436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1135009369000722476) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788973043740) (lf 860290893927120932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3318163) (lf 7969939272735994298380) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 1117024662070427760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 1080963973643927606) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 882810542942093372) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391803) (lf 7231889378995314442276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 972878681561825336) (lf 13221568645)) (node (lf 12282290311) (lf 138546786959384) (lf 12282290311) (lf 12282290311)) (node (lf 1495245658788495372) (lf 1080983764853276756) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 702640716170477700) (lf 107212853379100) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 900825489059872796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 801717705861644300) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549821) (lf 7231871351402665394188) (lf 16980549821) (lf 16980549821))) (node (node (lf 3691175943) (lf 105564055699520) (lf 3691175943) (lf 3691175943)) (node (lf 12953526455) (lf 1135020364117164076) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 860280998456541222) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 9002749779680795328532) (lf 3375385) (lf 3375385))) (node (node (lf 121508719730829) (lf 702640712344371216) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 1080966172667183162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 138554573144292) (lf 972885284470063172) (lf 138554573144292) (lf 138554573144292)) (node (lf 3293509) (lf 7453367401470543560740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 138549404860483) (lf 8117477227315245695044) (lf 10134560903)) (node (lf 32438613270539) (lf 927847081589604376) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583948817) (lf 105014501302310) (lf 7583948817) (lf 7583948817)) (node (lf 113643749955258445145505848) (lf 8117333079141820743688) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 105557613084716) (lf 11745222791) (lf 11745222791)) (node (lf 12013838485) (lf 9150512887853136592924) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 105012756545548) (lf 16711885001) (lf 16711885001)) (node (lf 2105591) (lf 9002812825677532119052) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846089) (lf 119860190535770) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916399583387) (lf 7084387489496965791790) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 882810541734133802) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8117396136133673811988) (lf 3178789) (lf 3178789))) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 9298086860234290741312) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 108858631249990) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 7231889380094826070054) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8117477213021594533930) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 963849490866536464) (lf 1319057) (lf 1319057)) (node (lf 118760746303684) (lf 138551887888468) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880243) (lf 118760074444888) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490069641) (lf 10939105304) (lf 1098993765584797778) (lf 13490069641)) (node (lf 1351112876580175884) (lf 136347495596056) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 51132995625029) (lf 860288693024784392) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255266907) (lf 9003001974662858768392) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422740499) (lf 107214061338670) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796967) (lf 109963377033260) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020317460381850) (lf 972882532805312532) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249018097) (lf 7748515293456293724172) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 131954482479188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227884572) (lf 864791189650931766) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274567) (lf 105015306682418) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 9002920916466635718676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3539313) (lf 7748515317645549535288) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1116978477548142616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576127045770) (lf 8043744299713359953998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549875) (lf 7231754255613330292744) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 89620667007004) (lf 13624369291) (lf 13624369291)) (node (lf 16174669969) (lf 783712102706954268) (lf 16174669969) (lf 16174669969)) (node (lf 102762089264516544363790356) (lf 105012488110088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14020102025499227619388) (lf 6789140486433576091660) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10182728842672787832836) (lf 109963646361658) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 963875879145439276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 891802892548751396) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 8117540246923703418892) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 819734300642705424) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 9298122883533751631926) (lf 516143) (lf 516143)) (node (lf 13355992209000575352874) (lf 909830485197799484) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3277117) (lf 765702103586127908) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 7748515319844572790844) (lf 13221666949)) (node (lf 1515687) (lf 95663149137944) (lf 1515687) (lf 1515687)) (node (lf 5302181903) (lf 1135039055815114836) (lf 5302181903) (lf 5302181903)) (node (lf 16577880247) (lf 7969660047360073564168) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771571798148) (lf 981891931620196380) (lf 85771571798148) (lf 85771571798148)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 16308953267) (lf 16308953267)) (node (lf 1108004270019068054) (lf 882810539720867852) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056891) (lf 6567806579146423091212) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 136347495596076) (lf 2039993) (lf 2039993)) (node (lf 942187) (lf 882810541465698342) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939724) (lf 9297861653864642740240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 9298122885732774887482) (lf 680003) (lf 680003)) (node (lf 16913350884) (lf 107764958167108) (lf 16913350884) (lf 16913350884)) (node (lf 3227975) (lf 9002893903664964468772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 89619861700624) (lf 8117513256112264724548) (lf 13355835527)) (node (lf 58827026554891) (lf 1116998268757737496) (lf 58827026554891) (lf 58827026554891)) (node (lf 50033618231379) (lf 107764958093380) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956283609) (lf 7748479262460251439112) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 117658683621420) (lf 1187857) (lf 1187857)) (node (lf 12685090965) (lf 1080949679992766492) (lf 12685090965) (lf 12685090965)) (node (lf 67626072694859) (lf 860277698713649172) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056431) (lf 7453313345080875483148) (lf 2056431) (lf 2056431))) (node (node (lf 1946378251) (lf 113260637093966) (lf 1946378251) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 9298023799943902789678) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 909820589593149482) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 7453331363877431509012) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 900825488254566416) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1116998268757901376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 972888583004946506) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293523) (lf 7969822193439333613606) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 9002857882564526833714) (lf 1335429)) (node (lf 319523) (lf 1134986279256752144) (lf 319523) (lf 319523)) (node (lf 118760746287240) (lf 1135024767264325718) (lf 118760746287240) (lf 118760746287240)) (node (lf 9224480056519836713138) (lf 120959097700444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 102265520603160) (lf 5033271307) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 1117024657037197336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 46734814781461) (lf 882780300131205128) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 6272559594774731063308) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1116992771199516716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 105013293416468) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105537) (lf 9002893890470824935436) (lf 2105537) (lf 2105537))) (node (node (lf 18143888187405) (lf 981902377450422358) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 9298023804341949300790) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 882806688410271800) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 9002956945263654748180) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 7748524324844804292664) (lf 1409392645)) (node (lf 30239724199943) (lf 102258474057752) (lf 30239724199943) (lf 30239724199943)) (node (lf 614413) (lf 9298140911126400680014) (lf 614413) (lf 614413)) (node (lf 1135043461982863588) (lf 630578721601978376) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946263563) (lf 878301993364799516) (lf 1946263563) (lf 1946263563)) (node (lf 16174817425) (lf 9150404801462079504412) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215052822) (lf 860268902083624972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599029) (lf 7453223273088327909388) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537312389) (lf 963872585778118714) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 1135012667535654956) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 945846088077295652) (lf 778319) (lf 778319)) (node (lf 3522827) (lf 9003001976861882023948) (lf 3522827) (lf 3522827))) (node (node (lf 88521223348365) (lf 79170474541072) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 9150449853951027707962) (lf 1564847) (lf 1564847)) (node (lf 1925291) (lf 990895278490615868) (lf 1925291) (lf 1925291)) (node (lf 3440961) (lf 7453313358275015016484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 9002902924058358759484) (lf 1006706695)) (node (lf 1351817) (lf 109963377033240) (lf 1351817) (lf 1351817)) (node (lf 131405532684431) (lf 9298140915524447191126) (lf 131405532684431) (lf 131405532684431)) (node (lf 9150697582724241866934) (lf 6272631650169745866760) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154239499) (lf 95668450738220) (lf 3154239499) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 981894680399265820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 909832137485139980) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007735) (lf 7969759128750899150860) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 1116999922857476160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487963) (lf 1117010363385823276) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 945860936248999974) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 6936777493816350752788) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 79170474704912) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 981894682815184960) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 909835989198389318) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 909817291662245924) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 9002983993249698086980) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 117661166649368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 120959097626716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315284696) (lf 9002857859474782650376) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10035172900632860393480) (lf 136347495456812) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187349) (lf 8855401011470265925660) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 828739304229896204) (lf 1958079) (lf 1958079))) (node (node (lf 3959644171) (lf 981897981551394894) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 927837186387722286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 105014769811498) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 846758100785922068) (lf 3309863) (lf 3309863))) (node (node (lf 855771900466610318) (lf 8043645186436697161744) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 127008023060679) (lf 9298122889031309770816) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974511) (lf 111057654505546) (lf 1974511) (lf 1974511)) (node (lf 3408215) (lf 7305793449980110340134) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 9002902911963730853926) (lf 90117)) (node (lf 2214797329) (lf 963880281084444688) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 1080977173689270350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986896947) (lf 990907373118521426) (lf 7986896947) (lf 7986896947))) (node (node (lf 1188963496369373188) (lf 981874338628845584) (lf 8117513259410799607882) (lf 1188963496369373188)) (node (lf 1053944578863022218) (lf 963883575726948376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 860268901815189512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410180837560) (lf 9002902895471056437256) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10805715085) (lf 864786796906020910) (lf 10805715085) (lf 10805715085)) (node (lf 846777896962130068) (lf 819750793317302316) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 138003407855819) (lf 882786897200971796) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 7748479264659274694668) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 117658683621460) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 1135002771931168814) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876165) (lf 882803389875388466) (lf 1876165) (lf 1876165)) (node (lf 3309867) (lf 8117450179329202356244) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3178857) (lf 9003001997752602951730) (lf 1204363)) (node (lf 1400995) (lf 9150666003643397701648) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1135039060915486832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528306045013) (lf 134148204068959) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9597722763) (lf 113262784528408) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 109961632120860) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610181) (lf 945860934235734024) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846250203) (lf 7748299120674179547148) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 864791194952532022) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 102260219002924) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 860280998322323492) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 8117477196528920117260) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569869) (lf 1117012565295038554) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1135017069474971702) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044900) (lf 990896933730746424) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211577) (lf 1098959680724336660) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 7969939296925250109496) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 117653515894808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565261) (lf 1080981565829988436) (lf 565261) (lf 565261)) (node (lf 7986798679) (lf 6567707497755597504520) (lf 7986798679) (lf 7986798679))) (node (node (lf 86321394720907) (lf 927831143905607708) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878437907) (lf 8855274910680699322396) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441649815) (lf 860280996711710732) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050845) (lf 9002749775282748817420) (lf 17249050845) (lf 17249050845))) (node (node (lf 3691192343) (lf 109964250579008) (lf 3691192343) (lf 3691192343)) (node (lf 12953526455) (lf 136352864600108) (lf 12953526455) (lf 12953526455)) (node (lf 140752254075040) (lf 90166933577764) (lf 140752254075040) (lf 140752254075040)) (node (lf 3277077) (lf 7453223277486374420500) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 7084252365015470014480) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 1135017069743407162) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 909834883244310596) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 8117414159328276348964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 990895279094595644) (lf 2617434119)) (node (lf 32438747504683) (lf 1116994970222805016) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071970524325265550) (lf 105012756471820) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305946681) (lf 9002749773083725561864) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892722831) (lf 102265520603180) (lf 13892722831) (lf 13892722831)) (node (lf 12685041829) (lf 7896134290838605381660) (lf 12685041829) (lf 12685041829)) (node (lf 1549287205854937112) (lf 972854491702034444) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 909407) (lf 6936777489418304241676) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 13423108180) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 6863008546213539004462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 860288695306485802) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 7453313349478921994260) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 783705505637187600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 7896134310629814681664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 990900782491205702) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 9003001990056021557284) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 90119) (lf 3342681) (lf 7969840210036866383914) (lf 90119)) (node (lf 12953329821) (lf 8043708236831480463376) (lf 12953329821) (lf 12953329821)) (node (lf 110514274869385) (lf 119860189937748) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 1098993765584724050) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004103) (lf 1116999919636250640) (lf 9002984000946279481426) (lf 13490004103)) (node (lf 33538124898317) (lf 1135020364117164056) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369477) (lf 860278797419986952) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 927837191689322542) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675118133396) (lf 1080959575597105196) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 990912328639266970) (lf 909808494965243924) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249050865) (lf 9002857861673805905932) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 131948912214051) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 9297996782744185028662) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 945860937054306354) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 7748542319452104507412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3539307) (lf 7969840217733447778360) (lf 1597587)) (node (lf 1315106069726666786) (lf 864776894657298456) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 129207314768011) (lf 1080977167783460942) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936103172250566740) (lf 6272523563778688778248) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476787339) (lf 136352529055768) (lf 11476787339) (lf 11476787339)) (node (lf 1581231) (lf 1080949679992438812) (lf 1581231) (lf 1581231)) (node (lf 51132995510293) (lf 990866690986729480) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 9002677717688710758412) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 1135007172595253302) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 109964048203820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 882810541331480612) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 8117513225325939146764) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 1135043458626453624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 1116992771199762486) (lf 532543) (lf 532543)) (node (lf 1621361844068098148) (lf 882808887433527356) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440955) (lf 7748398213060121411620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 9002983986652628320312) (lf 10000375941)) (node (lf 15503646887) (lf 819750793317302296) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 7305577260705321746440) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174300680324) (lf 963859940924637212) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 864776895999770652) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116066455) (lf 860288693293219852) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664395965) (lf 7453232280287582666764) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838659591) (lf 105558753960000) (lf 5838659591) (lf 5838659591)) (node (lf 16711622839) (lf 117653516222508) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 860285396503117862) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 6936723450620822208532) (lf 3424537) (lf 3424537))) (node (node (lf 6936696433977169445004) (lf 7895909104260166680592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 1116994970223018042) (lf 565315) (lf 565315)) (node (lf 138554573144292) (lf 972885278027612228) (lf 138554573144292) (lf 138554573144292)) (node (lf 3342661) (lf 7748515306650433257508) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 89619861536784) (lf 909834883848290372) (lf 11208302727)) (node (lf 58827831877675) (lf 105558753935384) (lf 58827831877675) (lf 58827831877675)) (node (lf 925713) (lf 105015306608690) (lf 925713) (lf 925713)) (node (lf 136905775554777) (lf 9002776794681489833992) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 113260637044780) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 9298086840443081441308) (lf 16443138213) (lf 16443138213)) (node (lf 136354006221000) (lf 76972794044428) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210772) (lf 131954818441328) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 837765193840148526) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 882798991828877354) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 828743702276407316) (lf 3195173) (lf 3195173))) (node (node (lf 1564833) (lf 7084387473004291375120) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 963875879145603136) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 1098987173548294214) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 7231925408891845099558) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 8117513241818613563434) (lf 1106053)) (node (lf 1581217) (lf 981863889644453904) (lf 1581217) (lf 1581217)) (node (lf 110514207752328) (lf 981902379933450326) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315731) (lf 118754235899992) (lf 16846315731) (lf 16846315731))) (node (node (lf 900799099506311300) (lf 4496654360) (lf 9003002018643323879512) (lf 900799099506311300)) (node (lf 1433647) (lf 138546787287064) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 860290892048072712) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255266875) (lf 1098953083654569992) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 963865988708352046) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 100061195714604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 972858889748545556) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 7969876222341210996748) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 136352529055828) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 7896071254737473241142) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 1098983324385181746) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 7969939277134040809492) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 7969876246530466807864) (lf 1409359877)) (node (lf 1351813) (lf 1134992876326060056) (lf 1351813) (lf 1351813)) (node (lf 1053962173196812426) (lf 9150548944137946316878) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980582645) (lf 7305541231908302716936) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 85766403620892) (lf 13624500363) (lf 13624500363)) (node (lf 1581201) (lf 7084369465202851627036) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 74773770788872) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 6936714439023520940044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981044251920580612) (lf 927843788759089210) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 981890277923356716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 909832139095752740) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 972854492306014220) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 864770297587499024) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 900825491073138746) (lf 1581247) (lf 1581247)) (node (lf 1958123) (lf 945860937725395004) (lf 1958123) (lf 1958123)) (node (lf 3350935) (lf 9002776810074652622884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 882808888037507132) (lf 13221798021)) (node (lf 1368201) (lf 1116988373152940056) (lf 1368201) (lf 1368201)) (node (lf 131405532717255) (lf 1135043453861691476) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 8117233999950018412552) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 927851484870721564) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 882782499154460684) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056887) (lf 6936741460621285212172) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 981890282822516800) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 138546787287084) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 882796792805621798) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 6789167512429386874900) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 819734300642869264) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 927851487286640704) (lf 1614019) (lf 1614019)) (node (lf 16913400036) (lf 107759119622212) (lf 16913400036) (lf 16913400036)) (node (lf 3260743) (lf 8117459195324550135844) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 783715955024183312) (lf 945863680867319876) (lf 11208417415)) (node (lf 58827831861259) (lf 1135012667535654936) (lf 58827831861259) (lf 58827831861259)) (node (lf 102158438020456222141603906) (lf 111063492976714) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956283577) (lf 7969840191345168711688) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973581) (lf 119857706909740) (lf 1140973581) (lf 1140973581)) (node (lf 16443220153) (lf 1116978477548601372) (lf 16443220153) (lf 16443220153)) (node (lf 50033349713947) (lf 738671709124853780) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056383) (lf 7748461250260765179916) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 113262784577614) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 109962840408110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 945860936517435434) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 7748479269057321205780) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 7600923328666862616592) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 1135012667535818816) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 972888576562495562) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 7231970444888118886438) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 9002893911361545863218) (lf 1597573)) (node (lf 352291) (lf 8043744265628499492880) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1080983770759037018) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 120953259155548) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 105564055535640) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 783712100156801052) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 891817738707189768) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 6567707499954620760076) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 1116999921649516590) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1135007169977434156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 81370840555540) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 7969885229540465754124) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477269) (lf 1080981571400237142) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091067) (lf 109963377279030) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 891817741928415288) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 8117540251321749930004) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3342709) (lf 7969885253729721565240) (lf 2483134469)) (node (lf 56628540203047) (lf 105557411594264) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 9150666037728258162766) (lf 6241738821) (lf 6241738821)) (node (lf 2023543) (lf 9002641686692668473352) (lf 2023543) (lf 2023543))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 24740957921293) (lf 24740957921293)) (node (lf 131954281660560) (lf 7084387479601361141788) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 666609717040283660) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599005) (lf 7748371178268217606156) (lf 16980599005) (lf 16980599005))) (node (node (lf 85771907383428) (lf 981886984287633466) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 113263120072748) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248788697) (lf 972882533879054372) (lf 17248788697) (lf 17248788697)) (node (lf 3408145) (lf 1098955282677825548) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682645) (lf 963849490866044944) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 105015977771068) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 7969822192339821985828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 7969939299124273365052) (lf 2617319431)) (node (lf 12416491657) (lf 927841584031383576) (lf 12416491657) (lf 12416491657)) (node (lf 130855776895174) (lf 9150666042126304673878) (lf 130855776895174) (lf 130855776895174)) (node (lf 2039929) (lf 6936714436824497684488) (lf 2039929) (lf 2039929))) (node (node (lf 3154239495) (lf 95662008287276) (lf 3154239495) (lf 3154239495)) (node (lf 12685090995) (lf 1080973872201596956) (lf 12685090995) (lf 12685090995)) (node (lf 48934106603545) (lf 909804096918732812) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007727) (lf 8117333081340843999244) (lf 1007727) (lf 1007727))) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 1080983764853276716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 972882534013272102) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 9002812830075578630164) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 963849490866208784) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 1080973874617516096) (lf 1613893) (lf 1613893)) (node (lf 7449960527) (lf 909835982755938374) (lf 7449960527) (lf 7449960527)) (node (lf 3195211) (lf 9002920925262728740900) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13745036271623) (lf 109964250185744) (lf 990899677141106756) (lf 13745036271623)) (node (lf 129205167055019) (lf 119860189937688) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 12818645087) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284664) (lf 7748515291257270468616) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956877) (lf 136352529055788) (lf 9731956877) (lf 9731956877)) (node (lf 12684927125) (lf 9150548916650155622428) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439179) (lf 860288693830090772) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058960071049406) (lf 9002839847275296391180) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 963865983540953134) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 1098983323848310826) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9002857866071852417044) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 9150449830861283524624) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 9298276011418640646208) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105585) (lf 1098989367538212938) (lf 2105585) (lf 2105585)) (node (lf 3424599) (lf 7453367402570055188518) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 9002956955159259398182) (lf 155653)) (node (lf 4362346521) (lf 981894679593959440) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 1117005970708299854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 115461539561554) (lf 7718199347) (lf 7718199347))) (node (node (lf 1188963496839159814) (lf 981891930814890000) (lf 945866979402203210) (lf 1188963496839159814)) (node (lf 8633913991695749628042) (lf 981897974504865816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 666607518017028104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056315) (lf 7748542312855034740744) (lf 2056315) (lf 2056315))) (node (node (lf 10805715081) (lf 864786790463569966) (lf 10805715081) (lf 10805715081)) (node (lf 1098981675520901284) (lf 837765192095219756) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 120410684874907) (lf 891817739512496148) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 7969840193544191967244) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 117660831105108) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860077) (lf 7084387493895012302902) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876133) (lf 891817741525762098) (lf 1876133) (lf 1876133)) (node (lf 3375405) (lf 882786897804951572) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3211625) (lf 1098976173398753330) (lf 1335435)) (node (lf 1466531) (lf 85764859985944) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 1135043458961997944) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 5460866824533992112136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 117658683621400) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 927827290380140572) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 945830694914506760) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250171) (lf 7969660049559096819724) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 878307492667850806) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1080966172666970156) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 860285396368900132) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 909804097522712588) (lf 3285391) (lf 3285391))) (node (node (lf 85835946946058649289785356) (lf 1117012567442522202) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 8043708257722201391158) (lf 16980091037) (lf 16980091037)) (node (lf 1621357445551800420) (lf 105015709335608) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277113) (lf 6272640672762163413028) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9002956965054864048184) (lf 9463472261)) (node (lf 12282355879) (lf 131948911886360) (lf 12282355879) (lf 12282355879)) (node (lf 761869) (lf 1117010363385823316) (lf 761869) (lf 761869)) (node (lf 7986667575) (lf 6789068426640514777096) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 927848736091652124) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289668611578869858322) (lf 9150422815860589019164) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415255) (lf 765688908842614796) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249050813) (lf 6272640659568023879692) (lf 17249050813) (lf 17249050813))) (node (node (lf 5838675991) (lf 927847087293972544) (lf 5838675991) (lf 5838675991)) (node (lf 1515703) (lf 138551887888428) (lf 1515703) (lf 1515703)) (node (lf 17181671584) (lf 1098983323445657636) (lf 17181671584) (lf 17181671584)) (node (lf 3293461) (lf 7748371182666264117268) (lf 3293461) (lf 3293461))) (node (node (lf 121506572181645) (lf 900805697044971536) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 9298086856935755857978) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980517099) (lf 945863686705791044) (lf 16980517099) (lf 16980517099)) (node (lf 3195205) (lf 846766896878944292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 1098981670956892220) (lf 4765048839)) (node (lf 25841543503883) (lf 1135009369000722456) (lf 25841543503883) (lf 25841543503883)) (node (lf 925775) (lf 105013293342740) (lf 925775) (lf 925775)) (node (lf 66527500640313) (lf 6936741458422261956616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222795) (lf 102259078152236) (lf 11745222795) (lf 11745222795)) (node (lf 12685041813) (lf 8043708243428550230044) (lf 12685041813) (lf 12685041813)) (node (lf 14564384969) (lf 990896930777956364) (lf 14564384969) (lf 14564384969)) (node (lf 115457138689183988937637950) (lf 7231925394598193938444) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 13423370324) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648939) (lf 7084369475098456277038) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 860290894329774122) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 7748461254658811691028) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 7084369458605781860368) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 8043708263219759530048) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319)) (node (lf 3260753) (lf 1098968476817358884) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 8117414162626811232298) (lf 155655)) (node (lf 1319069) (lf 9150512881256066826256) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 131954818023508) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662515) (lf 990910678095855704) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731907717) (lf 1134996725959720976) (lf 990907373722501202) (lf 9731907717)) (node (lf 33538124849165) (lf 117653516222488) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327403610195) (lf 860280996443275272) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615675) (lf 8117540244724680163336) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 927848737299611694) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520786580) (lf 837769590141796396) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1126020867820241050) (lf 945860935041040404) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105597) (lf 7305793435686459179020) (lf 2105597) (lf 2105597))) (node (node (lf 14698111115) (lf 131952334995540) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 900825490804703286) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 972882534818578482) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 8117477200926966628372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9002857885863061717048) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 109961631989784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173398212802) (lf 1117005965339295822) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028083) (lf 6789032397843495747592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 138549404860440) (lf 13624270987) (lf 13624270987)) (node (lf 1433745) (lf 1116978477548273692) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 990896930509520904) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 6125057699778824273932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944596496389) (lf 864793393975787578) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 927847081589604396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 882795693293994020) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 945832894541742092) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 702640708586242064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 1135007169977679926) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 891817742196850748) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 7969759141945038684196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 990893080071340088) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 837765192095219736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1135026961187029076) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7453151213295266594824) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771571798154) (lf 963877533110681628) (lf 85771571798154) (lf 85771571798154)) (node (lf 12550856883) (lf 7896071240443822080028) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 860290892316508172) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980353213) (lf 7969741114352389636108) (lf 16980353213) (lf 16980353213))) (node (node (lf 5838921751) (lf 107215269298240) (lf 5838921751) (lf 5838921751)) (node (lf 1581241) (lf 119852807913516) (lf 1581241) (lf 1581241)) (node (lf 876647) (lf 860288695038050342) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 7231871355800711905300) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 8043483056850111528976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 1135009369000935482) (lf 581699) (lf 581699)) (node (lf 16108044516) (lf 990899682979577924) (lf 16108044516) (lf 16108044516)) (node (lf 3162439) (lf 8117450188125295378468) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 734172510832263184) (lf 9002920942854914785348) (lf 13355786375)) (node (lf 32438747488267) (lf 963875879145439256) (lf 32438747488267) (lf 32438747488267)) (node (lf 184725470298128) (lf 105015709261880) (lf 184725470298128) (lf 184725470298128)) (node (lf 136905775554745) (lf 9002812823478508863496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 10939433004) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 963856087936303132) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 7231952416195958210572) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210760) (lf 131954818703472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 864786791604420654) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 891817740988891178) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 9002839851673342902292) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 900822189719633936) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 981890277923520576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 9002812839971183280166) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3293533) (lf 990885383489945642) (lf 1138821)) (node (lf 1335331) (lf 1080943082922999824) (lf 1335331) (lf 1335331)) (node (lf 972888033719779464) (lf 1080981571735781462) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846315699) (lf 1098997069152944216) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 95668450738200) (lf 1098999263142936668) (lf 1138699)) (node (lf 25841409253391) (lf 981902372551442456) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 846751503112175624) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 6051198665889813790732) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1080959579020197934) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 963870381587218476) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869909) (lf 990896931314827284) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 8117450174931155845132) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 138549404860500) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 8043645207327418089526) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 860290895269298232) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 8117513229723985657876) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 8117450199120411656248) (lf 2483101701)) (node (lf 1876133) (lf 95660598984728) (lf 1876133) (lf 1876133)) (node (lf 614469) (lf 9298122896727891165262) (lf 614469) (lf 614469)) (node (lf 16712114405) (lf 7748263089678137262088) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 783715955829489692) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 900819991501651996) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 1098983321566609416) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227422780) (lf 7231862344203410636812) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182981046450943836164) (lf 102265520816186) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1080969471201902636) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 909817291058266148) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 9002983962463372509196) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 109960826650640) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 7600923351756606799930) (lf 1564859) (lf 1564859)) (node (lf 2056427) (lf 972882535489667132) (lf 2056427) (lf 2056427)) (node (lf 3375425) (lf 9002812838871671652388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 9002893916859104002108) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 837769590141796376) (lf 12416508041) (lf 12416508041)) (node (lf 113813078204559) (lf 8855419057754612645974) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 666607518621007880) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 1116999920441557020) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 109961632448540) (lf 16308986035) (lf 16308986035)) (node (lf 1108003719927611542) (lf 891817738975625228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056879) (lf 7231889365801174908940) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 981891934036115520) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 981902372551442476) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 891817740720455718) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 6936741465019331723284) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 864770297587662864) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 109964048367680) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1098986074036666436) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 7748542328248197529636) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 9002956971651933814852) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 113263120072728) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102157552558725185994768402) (lf 115461539487826) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641107641) (lf 8117414143935113560072) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973577) (lf 119859854393388) (lf 1140973577) (lf 1140973577)) (node (lf 12416491669) (lf 1134992876326518812) (lf 12416491669) (lf 12416491669)) (node (lf 67626072694811) (lf 860278798225293332) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023663) (lf 7969822179145682452492) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 963883583041880142) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 981894681607225390) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 972882534281707562) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 7969840197942238478356) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 864770298930003984) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 8043744292016778559552) (lf 127007486189767) (lf 127007486189767)) (node (lf 8657969257) (lf 990902975072010314) (lf 8657969257) (lf 8657969257)) (node (lf 3424597) (lf 7969840207837843128358) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 9002902918560800620594) (lf 1138823)) (node (lf 417827) (lf 9150548910053085855760) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 1117012567778066522) (lf 6107553867) (lf 6107553867)) (node (lf 68727597867123) (lf 1098999268176199772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885902347) (lf 107215269134360) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 819740897712635932) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076869) (lf 891787499385962504) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980598971) (lf 6789068428839538032652) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 864793387331960876) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1098983322371915796) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 891789699013197836) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 981894682144096310) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 909832140437930040) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 9002983966861419020308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 9002902921859335503928) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 13422133272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5033730061) (lf 9298239990318203011150) (lf 5033730061) (lf 5033730061)) (node (lf 8121147495) (lf 6051198663690790535176) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946296333) (lf 864780749122306076) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 900822190524940316) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 860277698176778252) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598973) (lf 7969732107153134878732) (lf 16980598973) (lf 16980598973))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 13422460972) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832836769) (lf 990896932388569124) (lf 14832836769) (lf 14832836769)) (node (lf 3457297) (lf 6789140490831622602772) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 1080943082922508304) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 109963645714490) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943787) (lf 891820491177246788) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 8117396144929766834212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 9002956967253887303740) (lf 4764803079)) (node (lf 1515657) (lf 100061195714584) (lf 1515657) (lf 1515657)) (node (lf 113813011087502) (lf 9298239994716249522262) (lf 113813011087502) (lf 113813011087502)) (node (lf 70926621122665) (lf 7231862342004387381256) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301985295) (lf 107214061027372) (lf 5301985295) (lf 5301985295)) (node (lf 12416606373) (lf 1117002669220626460) (lf 12416606373) (lf 12416606373)) (node (lf 66526426882073) (lf 945860934504169484) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007711) (lf 765688909446594572) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301653) (lf 1135014321366990912) (lf 31337759301653) (lf 31337759301653)) (node (lf 67623924949035) (lf 1117024657037197356) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 990896932522786854) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 6936804515414115024916) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 1080943082922672144) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 1117002671636545600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927727) (lf 945864786217418822) (lf 7449927727) (lf 7449927727)) (node (lf 3490125) (lf 8117513238520078680100) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13745036271621) (lf 927831143100301328) (lf 9003002007648207601732) (lf 13745036271621)) (node (lf 837765199679471754) (lf 131954818023448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 860264503768612872) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302812229816) (lf 8117450172732132589576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731956873) (lf 138549404860460) (lf 9731956873) (lf 9731956873)) (node (lf 16443220133) (lf 9298122869240100470812) (lf 16443220133) (lf 16443220133)) (node (lf 138003542139091) (lf 860290892853379092) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 7231970430594467725324) (lf 8658067577) (lf 8658067577))) (node (node (lf 85232590957988797898440714) (lf 1117005968225271886) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026797) (lf 981880382318870574) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 860288695843356722) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 7453367392674450538516) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 9298023783451228373008) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 113263120121934) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 972892981051457618) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 7748515307749944885286) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 9002812842170206535722) (lf 286725)) (node (lf 4362346513) (lf 1117002668415320080) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1135020369217814606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 115455701016658) (lf 16577896691) (lf 16577896691))) (node (node (lf 1188963496839159812) (lf 1080953530431176720) (lf 9002956974950468698186) (lf 1188963496839159812)) (node (lf 33538124898341) (lf 1080977167783411736) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 860277697908342792) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615731) (lf 9002920909869565952008) (lf 8389615731) (lf 8389615731))) (node (node (lf 720655664502898824) (lf 878307492130979886) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098981675520901268) (lf 864786790262095916) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 138003407790235) (lf 891794096455729172) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 8117414146134136815628) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 119857706909780) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 837769591886659638) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 909832140035276850) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 9002893894868871446548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3309929) (lf 7231970454783723536440) (lf 1597579)) (node (lf 1351717) (lf 819740897712504856) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 963883575726997582) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724918087124272316500) (lf 6051162634893771505672) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476770955) (lf 117660831105048) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 85767544471580) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 972882532000006152) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846119099) (lf 8117234002149041668108) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 107214598209590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 1116994970222805036) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 860288694903832612) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 9002920912068589207564) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 1135026963804553306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 9150512902146787754038) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1621361843598311524) (lf 1098983324787834936) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359035) (lf 6936723459416915230756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 8117540271112959230008) (lf 10000343173)) (node (lf 11745419399) (lf 136347495268376) (lf 11745419399) (lf 11745419399)) (node (lf 6241689613) (lf 1135024762163740756) (lf 6241689613) (lf 6241689613)) (node (lf 16712130803) (lf 6936642379230459625480) (lf 16712130803) (lf 16712130803))) (node (node (lf 702640716170477700) (lf 89620667334684) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357227327522) (lf 9297996768450533867548) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549853) (lf 6936723446222775697420) (lf 16980549853) (lf 16980549853))) (node (node (lf 3691175955) (lf 927848738507571264) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 113255335444524) (lf 16711622839) (lf 16711622839)) (node (lf 17181638816) (lf 1098968476817285156) (lf 17181638816) (lf 17181638816)) (node (lf 3326229) (lf 8117306064141126238228) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730837) (lf 7600761199080276983824) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 963872580610719802) (lf 12953559225) (lf 12953559225)) (node (lf 16980517093) (lf 945863680263340100) (lf 16980517093) (lf 16980517093)) (node (lf 3260741) (lf 9002857874867945439268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 95668450910254) (lf 7748542345840383574084) (lf 9597689991)) (node (lf 58827026571307) (lf 109964048203800) (lf 58827026571307) (lf 58827026571307)) (node (lf 647185) (lf 105014367084580) (lf 647185) (lf 647185)) (node (lf 113643749955258445950812216) (lf 7453250292487068925960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 105564055535660) (lf 13892706443) (lf 13892706443)) (node (lf 16443220147) (lf 8855364982673246896156) (lf 16443220147) (lf 16443220147)) (node (lf 16711885015) (lf 990868890211549196) (lf 16711885015) (lf 16711885015)) (node (lf 2105595) (lf 8117369110137863028748) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846101) (lf 117661167542358) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393267) (lf 819750795330633774) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 846770194809847850) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 7969822183543728963604) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 819734302656217104) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9150512907644345892928) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 108864469794886) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 6936741474914936373286) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 846770195413827626) (lf 155659)) (node (lf 12953329809) (lf 9298086833846011674640) (lf 12953329809) (lf 12953329809)) (node (lf 119310502109321) (lf 136352864600148) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880275) (lf 990910671653404760) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490004101) (lf 107212852920344) (lf 9003002015344788996178) (lf 13490004101)) (node (lf 1351112876580225036) (lf 131948912214040) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 48933972369429) (lf 860285394489851912) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332411) (lf 9002983960264349253640) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 95668451049518) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 864791188308672556) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 945837291984273428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249050817) (lf 7453367388276404027404) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 131948912214083) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 7600923349557583544374) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 990896933328093234) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 909808495569223700) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3482023) (lf 7453367412465659838520) (lf 1089541)) (node (lf 1315106069256880132) (lf 963856087935844376) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982089117834) (lf 1135020364117213262) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712114419) (lf 6936606350433440595976) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 85764860043292) (lf 11476885643) (lf 11476885643)) (node (lf 1974447) (lf 1134992876326191132) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 990866691188293640) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619420) (lf 6272631652368769122316) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 105558753935404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 891817740586237988) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 9002956940865608237068) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 79167790186512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 8855401025763917086774) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 909832140706365500) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 8117333094534983532580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 7453367414664683094076) (lf 13221601413)) (node (lf 1368229) (lf 864786790262095896) (lf 1368229) (lf 1368229)) (node (lf 7449731143) (lf 1117024657037197396) (lf 7449731143) (lf 7449731143)) (node (lf 16577880279) (lf 7748299118475156291592) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771370446980) (lf 981874339434151964) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282388627) (lf 9150449837458353291292) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 846753702135431180) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345000124) (lf 8117315066942334484492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 963875884313002048) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 131948912214060) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 860290894061338662) (lf 942183) (lf 942183)) (node (lf 3162395) (lf 7748380189865518874644) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939732) (lf 9150287701274697891856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 8043744288718243676218) (lf 614467) (lf 614467)) (node (lf 16913400042) (lf 990899676537126980) (lf 16913400042) (lf 16913400042)) (node (lf 3211591) (lf 882795693897973796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 878287698908119056) (lf 7969939303522319876164) (lf 11208351879)) (node (lf 58827831894059) (lf 981890277923356696) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 105015977697340) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 7969822176946659196936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842263877932630150) (lf 13086916652) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090981) (lf 981870486714220572) (lf 12685090981) (lf 12685090981)) (node (lf 51133398278219) (lf 1098955282677751820) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7305739392490930634764) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 136352865214584) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 9150449847353957941294) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 909832139498405930) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7231970434992514236436) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 9297996761853464100880) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1080969471202066496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 945866978798223434) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 7305739406784581795878) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9002839868166017318962) (lf 1204357)) (node (lf 303139) (lf 1116971880478834704) (lf 303139) (lf 303139)) (node (lf 118760746303624) (lf 1117010368754810966) (lf 118760746303624) (lf 118760746303624)) (node (lf 16309182643) (lf 1098997064119607384) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 107214597963800) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 1117010363385823256) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 882810539452432392) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 6124985642184786214924) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 1080963973643681836) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605909) (lf 990873288258060308) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105585) (lf 882782499758440460) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025429) (lf 138551552344148) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472891) (lf 9150449851752004452406) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 882810542673657912) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 945837292588253204) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 1368103) (lf 100059182366744) (lf 1368103) (lf 1368103)) (node (lf 761931) (lf 9150566958536455831630) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 8117197971152999383048) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140957195) (lf 878297595318222876) (lf 1140957195) (lf 1140957195)) (node (lf 1974417) (lf 7896026204447548293148) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 1098953083654496264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498824769596) (lf 7305649320498383061004) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537312403) (lf 107214866645050) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 1116998268757737516) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 945860936114782244) (lf 778327) (lf 778327)) (node (lf 3457291) (lf 990868890815528972) (lf 3457291) (lf 3457291))) (node (node (lf 121508719730843) (lf 927820693310210064) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 864793388674187322) (lf 1564855) (lf 1564855)) (node (lf 1925323) (lf 990896933999181884) (lf 1925323) (lf 1925323)) (node (lf 3408193) (lf 6936804524210208047140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3473789) (lf 8117459208518689669180) (lf 1105927)) (node (lf 1515685) (lf 864791188308672536) (lf 1515685) (lf 1515685)) (node (lf 131405532717199) (lf 9150566962934502342742) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 1134996726765027356) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 963880281889751068) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 891789698409218060) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 7748398199865981878284) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 1080981565829988396) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 909832139229970470) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 9002776801278559600660) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 109960826814480) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 963880284305670208) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1098986069003329604) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 8117477209723059650596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 8117540277710028996676) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 13422460952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 118760074371160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956054201) (lf 846751503716155400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140957193) (lf 136350381572140) (lf 1140957193) (lf 1140957193)) (node (lf 16443187365) (lf 8043744272225569259548) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825608357357961242) (lf 860280997248581652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 8117396131735627300876) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 981897979403911246) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 1080973873409556526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 990896932791222314) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 8117414150532183326740) (lf 3260711) (lf 3260711))) (node (node (lf 1564815) (lf 7896071233846752313360) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 9150548936441364922432) (lf 113812943986823) (lf 113812943986823)) (node (lf 1657395039200723048) (lf 111063493050442) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359063) (lf 9002857875967457067046) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 9002920932959310135346) (lf 1204359)) (node (lf 1351843) (lf 9298122862643030704144) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 1135026966287581274) (lf 7181295691) (lf 7181295691)) (node (lf 66528306159701) (lf 1098999263142862940) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 13423370264) (lf 5033517067) (lf 5033517067)) (node (lf 11745452199) (lf 837755296490553372) (lf 11745452199) (lf 11745452199)) (node (lf 64327672078421) (lf 909832137216704520) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315739) (lf 6936642381429482881036) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 109963645501484) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1098959680724262932) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 9002902897670079692812) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 1135024764781297750) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 1080973873946427446) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 945860937456959544) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 990873288862040084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 7969903268128231079992) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 113254932512792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241738765) (lf 9298276019115222040654) (lf 6241738765) (lf 6241738765)) (node (lf 8121147479) (lf 6124985639985762959368) (lf 8121147479) (lf 8121147479))) (node (node (lf 3020038157) (lf 878307490923020316) (lf 3020038157) (lf 3020038157)) (node (lf 32439284424723) (lf 837755298235498524) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 738667311078342668) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050869) (lf 8117306059743079727116) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677910035) (lf 1116999922454822970) (lf 1677910035) (lf 1677910035)) (node (lf 1405189058262908952) (lf 119860189937708) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 17181671640) (lf 990882084351082532) (lf 17181671640) (lf 17181671640)) (node (lf 3490065) (lf 6936714443421567451156) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 1116971880478343184) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 981894682412531770) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 891820484734795844) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 7748479277853414228004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 972880880585080892) (lf 2617368583)) (node (lf 101166211170440) (lf 981884780365135896) (lf 101166211170440) (lf 101166211170440)) (node (lf 130855776895118) (lf 9298276023513268551766) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306077785) (lf 7453223270889304653832) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956875) (lf 100066497314860) (lf 9731956875) (lf 9731956875)) (node (lf 12416606357) (lf 1135017067730141212) (lf 12416606357) (lf 12416606357)) (node (lf 66526426865689) (lf 945832893937762316) (lf 66526426865689) (lf 66526426865689)) (node (lf 974959) (lf 9002776796880513089548) (lf 974959) (lf 974959))) (node (node (lf 18143619751945) (lf 113263120769102) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 1135039055815114796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 105014501376038) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 7231952420594004721684) (lf 3408159) (lf 3408159))) (node (node (lf 778263) (lf 1116971880478507024) (lf 778263) (lf 778263)) (node (lf 125357748953282) (lf 1135017070146060352) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119)) (node (lf 3178833) (lf 9002956954059747770404) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 89619862028304) (lf 1098986069003403332) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 136352864600088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 630578720997998600) (lf 120410953375891) (lf 120410953375891)) (node (lf 1121531563521802424) (lf 9002893888271801679880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88520417976457) (lf 819750800632234030) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220117) (lf 9298140883638609985564) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139083) (lf 846758100181942292) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 7305757406889440149516) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 1080959575597416494) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 860290894866645042) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 7748515297854340235284) (lf 3195179) (lf 3195179))) (node (node (lf 2214830097) (lf 927851484065415184) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 963883583377424462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679251) (lf 972892974609006674) (lf 7852679251) (lf 7852679251)) (node (lf 3539287) (lf 9002893904764476096550) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p30006 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167433d43e58b060f92837c5c50b8e15c27c9c18d218903a603b859f080d039607480e500590f761e583dc9e9f3d3c24684a709463dfa7a7cf4f0936125c7c04f4f9f2612bc837448587b212127a6cf4d1e9e12bc7fe4f4d8936125c7a6515184020dfc8a7c173035141c624d9070a29b12bc24d90728eb71f043ad514b82f61a5423884f6a2931a741b943e380920f8a8a3c5e30bc215c2421c8451085068e8a391490342068c71251499ca6067471b51479c8e38bc0cf8e74a28b3e1c83c848f20e9423e7d0907d0932423a888c3cb008204cc88883dc890b185c2424ac5a2722b3c562837d1559401632983f909a53ffe7a8900509323ffa8a1cf7b20ba126482a4485824a12128a0ca7114c60df4523513f87ae170c2b85139a2722cdc1bf8b2686eb0ed41ba513d80a60f9289dc11b090d16662ce85990df50b2610e82c8a2730e0c1c48bb8a26f2bcc5e5837f17e144d61ec811b090944ce34e8374a1cf1c2c87351318e1e0f22897c3d9090944b62c8805d0b4e020c895c8270e67205c39951298dee06ea893cf1f089a3c9a892c0d505390dde1da8376a2470ed434e8376a243060c0e8511f8b8602cc14145ed8aee169a2f4c5ed0bd215c288ec7170a8d446e2bb83dca0d31114221843920d1446637786e70d01445e37f86b2a22b086c04f82788f93205c3e45113821e00fc24d90d1219204ca3a2c8170e8944463e587478f661d1a73ece891d22125c73e510fa21e12b424a8e8aa21f3a2424d8e90a21b157c2b086a8a217155c2ac86a8a213038c22f510787661c6410983c8a20b1c642a251038e020f02880c7910e8143fe38c90fe8f23212c3c850ff8426151a87ec0e3020d0c661d78318a1f71cc43e250f987aa01c40768406a1ef174c016817f03f11e2e42f878aa1eb07ac0fb81068ea7214c3a940d18d321a5c2b840cd819a005406850f3815210c23bdc0ed0ef543c60548432a1db1a540bd8360a1d70ed435290e78bc21bea871c3b50d4e1bea870c4af021a04d2117c579045d43662ca806507e1412e1168f6781021f363b58731909a1cc238ed0490b061c72394c19309da1aac299471d8f9a39bc11a8fbb042e43642b9822f0f9a39bc819858121b21c7481f83cf209615cc3b787290f920f7421e843b095e3bd48238f6700960714873813aa1bb085c3b4822e8d071a7437d467f8d061ba433f50d9806e00d487690328e3b1c741e590ea8e3b1c7487550cd838a033a821c217045d1fde0b587218fee217c3a4471d8e3a1104823471d8b02412c86c90dd0f9a39bc87087c50e421cc43e1871d0fd6438c27684fb219a410c7b385ff08f200342218ef50096071406480f10101438e86e855b0aae10ca86cc4af0952125c7b390472086046c86c50e18ae6156c2ab83dd0952125c8708432a1bb1f347378581209615cc01180a91dea00c42c19033079643741ee90e321b2411a86ec7cd1cde02a477a80310166402486e85730f921ca43b78585045a3eea874c1c901a1438e223843b21c51f362c2858320661f3400a858121d243c477a80a9020240fc068843b208e071418650f18b0643be2219032a1b3156c2ac849721b143a687484431de943a600a80a9020240fc068843b0392411a872c6cd074d1f3687585812096156c2ab90e50ed21c743f587cd008a011c77a8f67087a111c257903f208e433421947cda1ca1dbc39487c904b23eec02183cb0f9a160482585730aba156c01690e71ece12bc1ee50e78ede1ca43e483cb0b02412c2b9811b2086125c1ee50e584b2439c7dd50d7808a43a2118c217050e08c23e6c7cd21ae3eec02190eaa1af1f340348067002636842c49033007a010477a8f670202031c0d881b903f10da61b481f88f9b1f3487290d681ff03fc06350e580d63fc410c90e4a1db16247dd47cd803e015c036903b0f9a43ae2c19032a1d3040406547cd8ede1ca43e487690e3a1f342c883cd0b02412c2b9855b0ab20fc41ee84b3092e121482150e78086085c872c573045d438e81f80a91de9438682384fb2085437e32b8157065d437614485851f75436e3b4822ca1b3410c27d84868fb31f644258768a1af09647dd50d5838a04ea869c49b021e04d2868c57d0461433e32b815709a1433627684fb20860f442ff810f08f1432e09a90c98eda1d0e4168742a18f1d3440c8846a18b1a6c28650c387ae170c0598430a18315d439887330e421ca441a88270c4e42fe2a785a6a17b1a941b950bb814e0a7c14050b9822e04540fc47ef8f22212c41947738fde1dca3bdc5ef08bd0f861e983e08e5b1cb43bd47d5902e1f5285bc84b0fb142d61e983e4a15f1c743e64007800e001485750b38f9a1fbe42588228efb212c3be47258e4a1fba004c009000242c62c883ee904b1c8441250af86ae180416547978e4a1e5a3e7c7210f9d42b61e983e28eeb1dd44268792a15721343ba50a990961dca853c7950f0320f43c050a58b26169a39ec82f0e79174e0a881550059173e2e985570b9d428e34d90a1830a14321e1c3ab07850226044808d0059427e05d80f8a083427c81a843d2081427e21f8447205d42760c08185086506ee0d981bb03f1426e11080210ac60932116c217045901ce37686e703060dd2037c06f00e607e284cc04f07c9425e84b9099006200d474a5099a12e38f401d8e24a12f00cc01c803f1c4d) (q (ReplayFast.packedGroup 6 0x84c882520b841a150a904c2110a8d46861c782632341481e0a2863f096d1eae3cf87aaa2fb149c8be5205857a186c185517d870e45f2901c33b0286190418d520182ae13528ffc63f0ccd2c560a18145162947f60bf81ca823f048c08f81f8a3f7011c09d51f983060e640e551f78a5a15121fbc0eb0bca0fda8fac18306ed47ce12282a8a3e317bc0768460a3b305348ec517b86fa098c8bd436386c647be3d487b6a3db029c8f5c5b9050146c61ce91b08f0b098c1be828f0f0a1e243c587bb05361b541e151e9830644ca8f3c1ef05420dda8f2c14d0c8a078c3d08318a3c7016c12051e18d161ad28c0d181035d474e8e981a8a3bf011c04951dd82ae134a8edc3d907ae142a8ecc6450631475e37386eb0a1e07bc22f5117909e445a8eac85b0355474e3ac87aea2fb05cc346917d03551ce63a587388ec3016c2c98760a3a3216c35951cf82ea13da3c1c7270f0547360a2917ea39708348ce51c98bca0fcc23051c7809e0f928e2c04710ca00b28e1c04907c147063a587b9078946fe0c2852d03a146f615b85ce87ef0fdc23051bb825e069a8dcc3c3236f06ac8c6c7590f7943de2578611a31a0f720a0c6110cb1031606290f6827f050409f82c90f2e1c8a8cfc173233d06060bf81810059467e1c3919ea36b06140e851b38c1644d28d8c183224546be32786faa35b184437d51ab8bbe0a6a8d4c5a7234f20943b551a58d4a0dda8d1c17306fe06aa8b8c38d22e146860b9919f8d1a0d8a8cec7170a89466e2dc827ea3331c048cbc3c3232b1ad48c9c8210f6d46461318362a2df1c348b7518f809e0f828c6c7710f9513e634a841d09f1462e1e090e102d946263538510a30f04bc0b551858c8a053425c51838096032216bc6a1030e0b5c1bc51818eaa1d2c0b5517f8ea61d7a8bec6b510b71d6c42d517b82f61a541b1517987ea15c28bbc7590f4145d62c183dea2e705140b651718e020f0a8b7c20d0a6215128b6c1850a1d45ae2cf8404a2d307bc08351678f6621628b2c2110a89452e0c786a70a1d451609781a8a24b0fcc23086f509a5446e38383c2a22705d40d551038152033a873c6d1078520c63df8830a1c31d343de50dd83921512868c5df053942ee39287c6a163208435a509f828a05aa825c0ab0166117a432c06700d207e23b0c7270ec1218e0f1881a90c31794230485f8af6456a42ec3f309a5214e41086b690a315ec86e484d806a412a425cf4f228921160ff909e907b14d48a54837806e446a34cc69921cd20be1d89124905b0eac881482b842e444a40cc3cd2161205e01f90d0846315f4118422f842e08ba407c04121c11f0611190ba858b08741624229842e08a21e2c3ab07890a6e1d8829a84eb086c13a4279843609e213bc21b04ed108e1e7842287d70f341f543f1879a0fc218dc3af0635090610c8240847b086411e423f843208fa121c21904850a761d8829c85330ec414c435f875a0d7a115c21704550b2e10e82ca858f087416343c187560f021dfc3ab077d0ef61d583bc88ef0f4423b43ed879a0fb21f7c3cd07dd11ce1e8847288f70f4423d447587a211d227cc53509f11d3e3e0874e81431f0405047bf8f821efa0f1c81903c51d6640c87588fbb20643ee47b39032203a39fc8190e7d1d3640c874c80231ecc00847718f661dc239ac7b30e691e6e3d9879a8e4f205c3934815902e2052404c81710111f9e40b87e68fe3205c3f8472b905e1caa3c6c82f0f191e2641787888feb21143fa47fb908a1fea410c85310a12036429880c8f53214c3d4478790a61e1a3b3c85f0ecd1cde42f87368f4f217c3d3479d90be1e7240fc82d106d201e41688068f6320b43d847a5905a1e92409c83d10251f8e41e87e29007213440147e1909a1f823d1c84d0f451d96425876482fb212c0be471b90961c6a3f5c84b0fd51b9643286e4903b2184372481b90c61b923b3c85d0dc916c641585b08aa720742a947659036154a3b1c8210aa51d8640f855283c71d940f1475d8ec6078a3a7c76703c51ce63b081e28e6f1d740f1417d8e9e05f2050c73901411cae39b80a080231cac00847278e4e0042391c72300211c7e38f80108e371c6c008516380a242d21b0c3ad06c10d8e1d6836289ef14d427b44b78a6e12da25cc537097111e61e884788543088c15043e587a60f928a4c3b522910f8e1e983e2a2630ecc898509987a6426289ec3d3227944fe111913ea2670ed4899513b87b244ea88ac5af222943c61eb90f0a1db0eb487650f387ae43ca86cc3cd21b142f61da90bca14714bc85142a987720aa213ec22304f90a06111828084ff088c13f516187ae42621efc3d307bd10be1eb842e885b0f5c216432d876e0cb2198c3b706610cce1db833289030f642404379876a0de21b9c3b506e50dc61da8370849b0884126428384460a0a244c3d90911120e1ec8482880b0f54202432b876e0caa197c3b7065d0b6611282d8850b088c142440787aa101a201c3d508050ffe1ea83fe88030f54200443187ae10c2219c3d70865121e1ec848687930ecc1e4509d87ae4272074c3d501d1447e111911ea1bf0edc86f51018592440409a474b908a1d2a3afc75f03c5457e02083dca2bb1e843fec8190ff91e7e422879ea2b7189c8acc3dd22af1f2441c4fff821a44427a6cf4d1ffd0a8615080ab050145563a28838a2a7) (ReplayFast.packedGroup 6 0xfc93085430ede1d1409981350ed21e4402c816302ca35346ad82f305c219d46a78d4b0c720dfc2fe82ca949f1b340a4c1c9074d03665298d21007e03646b0857d208603646b0925714a634842be9261007e1dbc3b68745103e43a206cd26114a6348401f80d91916150c3b78745026a04cc0d081630291150e5298d21007e150c2c6ca531a4215e46af454394a6410c69041499a9e0bcc6a640d994a6348401f80d91aa215fc0a4876f208505265298d2124c200fc3a281350342353c364926281b3161c28986ed03d648c42a1405994a634846af857900b2052401f9261045a1dbc3a28a4f1aba48b46b0858d026a149c06c458d829216346a7922d1ac20bcc9338a4f1aba12ac2508d512466356a916ca4f1aba294c6908d5f0af201640a4803f045a1db440f876f0e8a498492b84ad21d304d431486ab24c5293e52790e9238e3542874d0e91ac201640a484af24a543a62c68d4f149e31a60e483b507662ee636583a6949f293c6a885831982294c6908d5f0af201640a4803f045a1dbc3999261042e19741f28d4900920f7c04b8c8b248e05946ad84091aaa0f3402e872696df197c2538626949f33042c68d4f14a634846af857900b2052401f822d0ede1d1493083b50766111c21e8d5d1aae1b342db83a70ba2064c2c08135095e3582482c19324b1163602c8149025207ac0f883b306f6163466081cb033a2a8232ec3b5077216e41f28015050916362c68d4b00b248b22c6c059076a0ecc92f8d590b1a197458e458d94a634846af858d1ac20b846a6925f1ab20dec2bc8059029200fc116876f0e8a498409481eb03e20edc1d98cc1039606745598131026a0cec24c8acf2476354232ec58d1ac2294c6908d5f0af201640a4803f045a1dbc3a29261120a197409a49058b1a35845298d211abe15e402c8149007e08b43b7838701b2197624c8d510b1f161c84c458d86f6294c6908d5f0af201640a4803f045a1db440f876f0e8a04a41da83b30c36495c185925f1ab2434c24d862904d30e1c58e414999ea052417882df1a9e49446a541499a9a052402c925482bf0edc1dc83b316ca0cec527414982921bb437b868114a6348402c8d5f0af208ac3b588250766097c91d8d51245e2caa0a4c05907662cda02ccd5f076a1bb437b83b9076649349278d4f1a92016467a82f105fe35346b0867b0cc22ee41318b6e80b3294c690924f1a920a24660924d1a9e357c2bc803f24c20164022810121d2357412e90431a9a1dbc3b68745103e05246b086c90b02498c09a84ab216a35420a4ca531a4215e43309257095a189a02cd26114a6348401f924f1a9249346a78d5f0af2085c63483a907720ecc64590430ed21e4493382f305b635846a5925705960b241ad835d04d2098c135890506a21d9438d8a4f16de16342c780590292057c32e8862a4cf294c12f526383260ed41d981a124c549961d28aa09297252c6a781a10d8e35724a5c6cb0a46357206cc74524c2294c690803f042e31a41da83a9076e0ee41d98133026a07f45f98bb716da2e444a5863302e6050c5f892030f42078c06d80d90e4d498e1d38d4ea4af180492b8d4aa4c3043c0868d591a96497e1da83b724bb049430b82d8a4b716dc2e452598d560e9a92bc3b5076e17f42ff82d9024a356292ac3b707662c3c19d8a3aa4a70ecc59750a7867629ca001c003000a09e485382caa4a349341da83b3163a489e9279226a49b294c690828724a148b61da83b3163a49149134a53a45a49146a482571a9a0ed437683b70dee0ecc6af8a5319ea0c0417482fb1ac219ec6a58d4f0cc20d5c5c48bb9066e4502529d22d248a352412b8d4d076a0edc1d9924d14a60bac17e8d4b1a9e0d5c12c8c8b02c6295451c8339071645043198a6494a7357c91692451a92095c6a683b50dda1bdc1dc8d610cf6198412c8c8b02c6294c523826314c5493612c922d248a352412b8d4d076a0ee41d98c8b02c629845278263147549161da83b9248948b612b8d4d0dda1bdc1d9925305f60bf467a8d61245a357c33d866104b2322c0b18a70a45b357c660925305f633d401c82fd1ac20b8c6a582571a9a15d4330924d094e12bc6ad8d5100a61624856922d0812322c6aa81632259494e66082571a9a0ed40f581f1076e0ecc6a7925524a60c0467a81cb033a2a7454f8aa106720e045628633155d494e6a78d611982495412b8d4d0dda1bdc6af867b0cc2494c523525585164942929c3b707662c6659b8337163149466a4924f876a0ee48cd524d8c02043492682c90f321e443a2883302660cf4313524d86720cdc925c13322aa189a916c4a7095e356c9168d50a4931aac2e7524781ee021a922c0a704f9490e25984bb1aaa49062c8805d07e148fe01f8133247b4324821523b8dda1bdc33d86812466097a91cc5910bd948de1dc83b3057548d625d9134a467161c918c40f07c548be20685ed0b223552916c40f215948ae37686f70cf548a6313881f0ed9489e1ab8d48a44b457425c520789ba481a8d6c3ad0d1a1d9a841c471083a145484146158c2a46b2911c68d0d69488601f8228a43f02f40ff81aaa43b1c5c8b2521b8422447290cc71b0e8204ca8bcc42522f1485e31f81450971485604187cd2085484e0c786a70a194846389867ca41f037c070802c817302e40b881aaa41b05cc3468360a20b))) (q (q (ReplayFast.packedGroup 6 0x46416c4255996a107c2208cac816f0174040846907dd0286863816a801335341db83b31a56350469783cb0142002405b87d7215e1cd43e185b119e209546a282f9083e349c69e8253190e00dc41b849d092248e49338d3b1a6e0cec19e860b226a13945c642559a9a0fc469740b79a5602846a080091a9a34bc2c883eb19e201042d887cb0e8e1cd412a8d3d0956169405b8d4507e3209c1f840b78be634f467883b5076e0ee42c08415049a157c2b085c90d9234a40d080b7026910566788d4d1a5e01ac643926702c60fc61288d2684ab34ac0508d4100123534697859104aa35142c086c70c72159c2e485f30b49095669580a11a8200246a68d2f0b22209c6938255190e01741f884b32472197c8d48d3a87d734ac0508d410012353469783eb1a7a1054693841f104e351220acd4d1a5e34ac6a0859104aa0be46438d4500ba0fc425991a91a761054251865f181d46a620984ea87d73534697922f07d6351425483dd0f8e207c4138d2705be0bc46928d290c02426e3568628904f198491c43eba45e3534697859121361f2c39a8253190e01748d440099a9a34bc6a08823104e42bc3e485b119e20fac69e909b1a8a12a41ee803d001210ec65e844b1a66491e2db90f2a137353469783b70772426c1108581245e0f74248843b088e34dc6998cbd0c16046c2db80a9009615c40168057248d48be01b922e87d7350441387c90b6233c441183eb1a8a107e2c0926c87d742bc6a68d2f0b220f2c37981f1076e0ee41f5883707ba321c000803d001201ac12a83f1197a093469384b30ac2491c33091351a66144420e8c4a87d742bc1e584971a6e497c692821d0c021d946a68d2f076e0ee4937824d0ac244d489d84b309f60fac20f8d32a4df16b402b801d07de112c20f84311a6549b6363926b8c721a4e2b385d08b6301041ee8421893212bc2558d371a8a34f430583598b0209ce3638638816f042408682d91a4902861a8865b1a9a34bc6a086ed0dee349c33d862f245e16441e5803700ba44b491c81631046209c67890af0f221ccc17682ff07de0fc40408d251a52035c259821d226a34dc30281130eca0b2c38d85db04e610843498359016e02842d8526989f612027ffc4af1ffd495e02192572085499e02e8082a4c732d43308c90a4c300fc0b19214a4b319841288d96a4af1dac4129238a4ab1844821525389321842928c2e71b5149360538284a48f157c2c590f308960fba921c253192d48ee3b18771045948ce6a683b70772162c2c8824d00d6326a917c253190d489e3e592218ee208ba901c55f049946a640c808108d21692874c0810b4a03c42f982baa17f0ed41dc85c301660a1210dc583043535466a884769bb300d41174d87a34e16926b0c0132159357e3a281348437086c02c4d5d904a1fb23e9c7250fa5356e2bc91a9045d355e2be90429aab14e406e81e2936326c419c89b29aa31fc43b7421b9a9a0ed437c81f7076e0ee4230913d216a004c00a8017005e0144024804f049a157c2b0828508620b646a884391a1237646b78c9f1a66361c1e6821b0512025c02e810d1a9e48826a8cce9197233546638cd918fa32f466183cd043a043402e809f045e353e393876e9a9b0edc1dc8cf58b3e01dc126466399ea198c70a86611c21198e33286631c4133d66d08da50cbe369a660c5b721e1016602c8cf51982322c6a84d4b812600740644cc1998211046ae4d218ee2410a660cd211aa2016467a8443086a33046ab8d49809607148814d2180b233d4645c05107c9294e0b480828a87184411640d98b220faa02cc0d900b235842578d510b06150a4a5c4fb21e1150e06c80591ac212bc6a885430ede1ccc2538d5b14a6348401f90992462330464583df081235542c6c05d01ee020202cc6ed03d615142c680d924c2294c690803f00b2150c3b4876f0f221d140988d4d0b02352417982e10cea353c6a5837f059617f44a586389ab301b42024d499a9a150c3b5882501b204a45298d211a9235442bf84991ab2182c92f83030d9618e46af865b2472355425d912f003e499c91784050b16169a6a4cd4d0a861dbc399858d14a6348401f858f246235246604d4da4c216345298d21007e150c3b787450262036437686f71ab612942478d511ab2163c2c3860b198206746a782f30d961a0431c4d49a48e322a2c6c0d90b1a356c25281651aa2322c2c3865d809242d22c6c58d05e6353c92682e11a9603640978a531a4219d4910876d0f6219746ae84ab092a35446ac85870c1618e43559227072119766af858d0cea294c69082f31a9e49349108769215e097464585810f220b846a580d924c235346ac8605059612641ab8d510cba35226a6c60b248618e429584808b1b03640948a531a9a058c0b38c8b1ab648cc6a884991ab2163492f83028b1b016419e926114a634842a187690ed61e444128d5f240615e485f40d9a4c2150c3b487910eda207c5298d21007e1dbc3a281350266163487480d91ac1480e02c82f305ce35346a58337059143a602c820124ae18a4313838d0e020cf46a783c11a9a1ee416d879f1a96480c16440d994a6348401f926101b235742a1876f0e8a04cc09a8059076a160436390e91ab6059c6a682f31a9e48b61bf838d179943a68748c8b0b1a294c690803f0a861dbc3e4923107ba3542874ca531a42) (ReplayFast.packedGroup 6 0x1c6c1f78243058a05e4226845104da1cac3ae43cd87ba090439687ca84e30ed41db925f079a499c1388d2b197a34dc64d8d4505da18341738cf105b2126400b80231c02031c866c00901e204049378c869c0316040f581f1039e1b1c2e885b71c0138260b18093190d38161c38bb69b3f49146914c9b879a497c1388d370bfe499c65e8d2b092e326c1f88cf1076a0edc16c80170212008c0208e01198213b423c87f30e8e367a700c4351a65367e09a8193019d326e92f8d37092e17fc1e585672486348c64d924d0c5220cc3f5847909da43c469985af1b3d326e92f8c9b19e2159c69b84970bfe0f2c92988330096490c69186f303e2367c2d78d3301523304866850c9b3f002410c87650b2635026a6c1491a79328e2c98dd084e30bac1749267079a497c1388e011a3a38246a6849905ba369c12c915b196909c693e82e924ce09c46518257199535be854823e99470b8c0f581f1199a072c19a861b076a1bb437b83b319d219ec3308ac484e3493c30d925f076a1bb437b83b305d20b8c16e827119ee35cc6b18d650082328c869867b1af2198489c4ca3821e17fc25787410fd611e42768cc1086a35ba138cca319f6367c02084af0bfe043c1e58009043209646d28c910b2620dc02d87c321521c6c3b28271047d328e7028cfd1b6612bc08782591b76328c8884e058c361bb437b82590cf645047028d1919621264087915b82c644428a0c3b5076619848a08ca31a1a320c2ff8497006e456a651c661008212bc0b18ca30bfe456a93ec61b076a1bb437b83b305d20b8c16e8d011b52365c12c8dd10cf6325c33081632281499e93385750af63742933c3cd1c0215dc710857705d63502700cd2b05d637521e6c22700d6499c70083cd1a32497c702849924ab010c92a527b802e49e601180caa4ef01140499275803a032a6a5c0451a9535360848d4ca4e7005c01180cea4e30cec19e8b90a4df016c02c5267879a374203fc05b02c601fa700c3cd1c023742137c23b04de1d92700c0431c02498e690883a9c030fc42ac85670bfa0bb492f8e0119ba33b424b92598c521aac2e84e0187e20464176925f1c0238842fe92538c52493635586938ab21a4a921c3b507724932919c04b21a9380602592330096125c25490d51c0148ce704849121aa3872874c009046e097a1e6d25f079a010c87482ed07e204642fe85670ab20b7c172822f0eda1dac40f88252466012c00485930de61bb42d285f30276071436785c8a46733746768ccb092e489e3308626a1d30f34021822724be43a46868cb9244e125c68e82e1045e1dac412922f2466320a917c009046e01e412f522780860f2c9178c83244e20da917c0430012164c1ee87c5104a48ba874c3cd008608bc3b787c921d212bc1ee50e9808608bc3b787c924be490c8748cdca487010c004822f24be494c70482e11b3e490c651805b24c1490e3b58825246543a624c83dc879b3344874822f045600fc680924505ca0f32874ccd10ed620948748c97246700242c9922f8b4a17cc1dc83b302020aea874c76b104a1dbc39980090b260ee41d9805b006a43a2901c0812256169287dccd1051235a26f5c6650b4d379e6f38037006233426f3cc97007a31f26eec5910b4936b619b89d29b37010c01b8c869adb2e3419d8bdc9a9b043c1da83b724be0b643068e08993704340878d2524be34da413c097013235a485f8dc080b300dc1ee90fb0101002602c824f001110560868cfa84e700dc3e587c50e6a2094041833b0bd9086e19d833d161d02de2af85d08013086c004806b80d615e42bb8d2a80d737442bf8d408013086c02c800900d6374405b825100b102de6d280431a9a379c37686f720861da43b7877d0f92094c658805d24c20f7468c80b70cf6160431982ed05fe36446dd924f0ba235e42db8357050e44546fb40b7876a0ecc2208e19083e388424b8e0524be0c1436681c7074d01ae02c821b00121bb437b806b0cb60d4433d85810c66209c02190430ed620946b685aa80d7016410d8009016e09cc1e5804320861da43b7876b215e1f24412806b106e12bc254849704a2186c6a683b7077210542c58591049a34146f18ddd0026007c92f8305038e04ea20ac5ed0b4a19846cd805d082901ae004804320861dac41283b7077248cc64d806b049a15542af8d858b4a17cc2e64c9b8c36353464d925704a2498a139c0590436361413990429b0b1dac41280591a9a086c6de85910b4e496402c482780b2353410d8dbd0b22209c3b588250b4a35b62f985ce904f0edc1dc9043006a325c2e8806b240502de02c821b001202dc4148771208608ac021803f1baa340492782ff079b35a41438da8816f016410d8d4d016e36f42c885a500b2086c0048dd50b0217cc2d886310d8e1b246d485cd1a9a36f41e682170de60ed40f883b70772157c2db85b9049a37042878d6900ae007c035809f050e121c16c8c97045637146c080350ed2044c38d45b18b0218e42b385c884e700d492140b780b2086c0048d4d0086410c3b7876d0f921ec41ee80b71bd6493c6b682731a0a0bb417f841f1b0a36b46f18357050e148c290839084e7160424c84ab1bba378c3058272816f164405b85a4882b11941f742558aaa157c2e640b780b2086c00485910086410c3b787330ed242bc05b825304a90fc61da83b707d7)) (q (ReplayFast.packedGroup 6 0x4342bf8043093212ac25284af19ba33946708ced0c1608f41798cca847b002418890430ed242a43c890b705920b142a8854f047a0904136805700b6019463e8cd5081a12ec2008481089613b427d842319b11d8e1da83b302f21d8c67c84ab095e363c2f68d928ec705e43b187810f2a12ac68c479582f21d8c3c08d191c3212bc6348e208f0300242c987950f6234540e4878119f620cc1798d1c906715fc02183cb001208643008497208634343b487650b5a16bc4a58d088f0300242c9857f00860c44821876921521e44120800d059218043c047b18012164c2bf8043076e12a424e8d1d1a220bcc67d831120861da48548791047a0904917800d00ca320c1628d0504c6103458847958afe010c25584a5095e410c3b490a90f02072470e8e0d05e600242c98da3245e0c446568241008a015c0328de3020210340494781876a0ecc1d386c90f011e0e10091b88f030ecc1da83a70d9a3872160c2c104791d8e92283b5076633dc25584af1aee35ec2f6c1c9177104d61da83b30ede1db43a2881f026a24143144421876a0edc1dc8b8716ce098c5894391a47a04d20d0c113034108ee2bf80430459068630284788267004413881331b52333467e80430afe35fc08690430ed21dbc3e481a11926097418141a1a48a35941e580090432016c38d809f1b5e16dc1ee8499095636cc4a58db682670044138813319a2331c65c80430afe04340cd822d0ed21dbc3b6876b0ee21e443a287b1104a0c0c185823b0596153c2fe81a10cb617b467441a18b020d6431c8ce50d5606841c8423b821a08ec09a84990956129466e8ce50842338211dc357198604341e583b707720ecc0d0838706fe33943638b9916e20b040048219076a0ee411d82390ec61c6c2d680950509066e143924f198504ce00882710266066a19fc311067d066e6808d810616066c086803f001208641da83b7077249146b4828706ae1e044728b0d160a370411c809f0f0644520cdcd01076a07ac0f892450d8e35a46e681cf050e0d5c0d08a9e8267010c2bf83030616410c3b787c9026633e41ee8499095612946c58d8f08423632099c0430afe410c3b4877d02f2066c3ca828702651e560998357222a34243c086c7088234523c0c5810ebb16dc2e8419b808615fc821876d0f621da43c8877d001204342558781050e0d5c16282cb0aa217f413a8279052a02742c083510c720cd43558391025e066c3ae86c718f11e0692284a5095612646b98d771aea1086305867506b105e62bf9254829315fc02182870a8504ce9228cf681371efc424401184e234ac65e81490022349404d8cf11b3e349c17c8d4502f215ec0258d290de60ed4376835702660424210813b038a1b3c5e64421876a0ecc3568d3d038a2afc1c68bb682670d5c30082cb0f321e543c887f10f0220cc099417980961082099c6290d561ab469e81c5026644546998cc109da13ec23c8d36813734a46938d2503d607c4094830b0136064c0e78041021a05e469d84a5026a1d043a187910f8e491469183570596152c1ee41798cea1b1c0bc4c9b85961e6c3b141798082043492285811a4618e41ab85fd0c160b2c69b87990932357a04dcd29013612ac0bc8d3c94c71c1433388490f7e0f123aec009076a0ea41d9831303c61ef45308a6308a31c141e24179876a4914691835702f22a7c0978a3882f31b1c099409b9a520ed41d992451a460d5c04d8abf07122eda099c3b5076604cc563838b157504ce1da83b307120e3c5dd409b876a2c8a02fc38d165100461388d2b0292349c6928cbd02f20ed41d982f105e633c46a2810d0082180402f88390e8a04d40c98011074d017e2bd83b5076618a435583a70392110469e40119a8a18042bd8041021a0dec1e58cbd18ce00241d486ab0c52491441988391076348c3c8874505920b2c09a813302860d6c0fe80110e6e1d4422081aa8023086404d805f002105e617882f319e212bc6a24149997a05e42288149076a0ecc3ae8cf1095635323aec3b50766070c1d34451829234940048311076a0edc1d98d29248a348c1ab8b851716057e1c58b0c8293057c692800906220cd40a48d291a4a0ed41db83050c662e241ab8d9e8293114469b83a50eba0bfc0a4475d866a0c24396c04b0e57046c09d4451892e12446a286cb1a79108624b84a91a6e34f408d90d4879b155c2b3863882930cd467884af0956351469e81490d960c0a0a4c335076a0ecc0a4830282bf196c692815f079a108467843cd866a34941da83b3079a35142548d3d038a439418243cd80120c442c083cd1a6e12449368d3c879b16049228d23076a0edc30586390d9234a4121c35714a905e66928009062232f40bc854b0af6090c6a2415fa48a348c0048311076a0edc1d9833d02be2e141318b0e8487491469183b50766090c1ab8d290d920e9c17f819319e20434020910084870ed41db8b8682f334940048311197a0ed41db83b302f233c41218b91170e0cf45d583cd05fe18cc694838117590f3669280090622012c19a8d45060a180431381c3106604ec3c881090591090e0048311076e29720bccd25197a04348669111008204340048311197a319c0b0816702ba058c69d8c87008a090c704840d1a5e01940bc42438012015c0368d2f0b2a0f320bcc0090b2a0f2c10c83a907ba1f0c85790a90f22) (ReplayFast.packedGroup 6 0x183431c4e3d816214042194e1d84160f2270cc201234538262c4913c9a4b00fc6924e018c020b226f1c37b03950e4601f83908fab1f543b74d858b12014c6c24dc99b0e410a6dec03f208536de8d390429b6742a43974daf814e0a026cfc5b90f81363e39a87d69b1700d402d92149b0b10248564d7b8046005409d484d80b621326bbc2bb04a20aa26a2c28d1a8935ce08982ca9a6f113469b4d5f8f220b1a6abc60506220b226a8c5930b4935362dc85ca9a8b15e469ec03b045934de032859507dd34962ff8d2521a502de2aa80b69a5f0f1c1d34d27a3261ac2692d1550c513456197833105a2343612585709a1303748d54d0590061f1267ed1930d651d1e08d8482847b180408683dd0f861f2c3e387910e8e08f2672c5b7085932ae036840099031a9c0c7837698f30e341c38a6096df1c0434591968e5301dc8b54683873644ca31ec7110d011776385868289e315dc6f543e9823e44ba141c1e522d106862ba8b6e8297019411f4061809201440308e5700a601240288e3d0b060f7c01781a1091a124c7288e530812392c72a8591050639040a58e47051a15f4116876b104a16e46c2428380a201242468e510812392c72a85910bfe014c71e857d042e00bc1e8828924760124028802f00a638f42468e511caa102472585910926394c2c180150b5a16bc7268431089617443668e4704621da43b590af104a0fbc0328e3f0afa169c33082511c8906862ff80530092014471e8583005e004c0d08e4105060fa402880490b06174436684451ca50fa604b82890b5a157c2db8e4d087e394c36683e909e22d4a1f4ce4d0bfe15f410b84ed21b60f4485b87eb0eca108c239844b07d212cc2038e4a89e30dec2ff857d042e320464283d1169a13c411687690eda1df43b2881f04ee189c2ee86fd0c7a42c440e428380a601240288e3d1c8215f40178e4704621db440f86290d5617442db84391c990686029804900a238f42be8583005e005423785b90e52393421984ed03421fcc3b882831c8e20ee146822c850716e40a59213050506862dc85ff0342390c41d8e4706ca0a0a41dc5b90afa20ea394c5b90bfe014c02480511c7a15f42c1802f0e52391c41dc28d045a1db440f92588e53052c21f8e5282971b3467c40618b060124029802f002a31e4030814a88ef13a488e414b829611dc21c8e5e89df197c2704477893617fc08785b7086613b423c87f30e8e067c6728e5a833f0674869414b8092014c030814a832b1a6c284414b888a3982030c49b0bfe043c2c18049005e085c2be872900c2434c3a087430e8a1fac3b6883908f2205c31482890d5617442dc85b71cd213bc73340618e5215f410b849b0bfe043c2c183df009e0124028802f002a0f440ce8199032a067c0d18caf195620ec67c8e690512025c41588170ed21db43f5871b103e11dc23c814b0c52189c34586fd09ba1ad474688590812078c0308e8099f316e42e8483b833e15f410b86ab0c5220ec3b88817051239a42dc839b05051ca6017872899bb16e42e647298e52355a65cc29f23d51ca62be849b0bfe043c3944c798b060f7c0248053005e11bc7318e930af232e4247910f1d1e1024741859118f233c43b5882519ba361263cc28918f216e47354cb980923a4c0298e630b0600bc65c4cf78ca615c2678c579045932e62bc810f197233762db84391d0d32e665c8cdd1cf211147488ce58d9a174266ec19d219608b265ccc79088a3a42656c5b7086131e614685d10d9a39e2394c7690ede1db43f58745103e11e486987290c5131a62e18432979b164c02d823e977317fc0898d511bb12e1e2c8805d07dd2dc62c991e2949f16442d3471fa1561c7a482c657240120ce1ff840700da1062407c03b006a38c2007c1130596108411640038006152c11587690efa1e440074003858e000c3cb876d0451066e0cd8cc68ec71084821419b83360bfc666419b85f2066c021857f045a1da43be87910ec6330c85f90a900121bcc37681f10dee332c188880f0592153c2fe860504823374032913b19aa143c91a868106b1203e004800d0482164c674476380120d5c3b1800e8f6313ec89d400f858e0b142a8800f04f11d8e17c8311199508f640f82cb101e0e1c31441678086410a09ac3b50766293a099c01104e204cc11e8d8119a2340401f810d02ce372409a87630ed201ac8214763801242a43c882c90a9e17f430282411b8a016c0328c971b7a011408084bb24f244ba2f6c57d0c02410c16484218f221da209ac011026a09c46c080090622365c66883b507660bcc6ea84ad149e373209ac2711b020434668800908420c446cb81350c021ec20b3ccd104e23604680810d0ec617b40b38135826a1ec61798dd4826b00fc2be8134884349142108d688bdb34041da83b3094e12842f68dd48ec734041da83b30c0237543b184a10bdb17b46e647638c02375417981679a0200241db8d970622059a11ec133002209c400483b7008615fc3b18cc71972043411e8cc30f62332c18890430ed242a43c882c90a9e17f4302824119ba015c02d806518fa33544198ce1094a059e0b38a5c90670ed41dc840d09761014897855f00460a123d8c7b1095e20ca3d8c7b110670bcc67647b184e2331c086857f0086180409ac135208508f611e81788f2b0c442104781a2e209b639b87b4847b)))) (q (q (q (ReplayFast.packedGroup 6 0x43c49748a2d08ba0c2c186927f09ca0f9c15e9303066a0ddc0b78319261a069c54c83bd0e0e1ee43c1879f144d069e9868ab50e0e0f143dc87bd0f3e1d645138389034e291c0978b50944f2ae48ec8afa86331c1418c83c51ca21ee43c18b00863307541028201144e28bc32092250631394638283c50f721ef43cf875916020e240d38e511486476451b4e51825e49bc5894b018f3e2c045138a2f029a0c62580c79f0ff649bc90b8ab6811b097404692b5061928b615682b70b6617342f880e322d208d42aa86f9016a43c4974845d06160c3493f91b9057a0cd4728816f145a4c3458083bd0f7a1d640d58adc96032d0c1c48adc956b2c041c48b5c945b1c148b383c50f721e7c55a878314592ad638283c50f7a1d643dc879f145a0e240d38a3d025e2cf2516ca2d24de2ad28b3c205040228b2429c51b22cd1ad642986b494632ae419b8a30a6074c0c16c530d840a0804518522785b20c2a494c9291155459e380838109f2459c911516d80ca09028a2c52522893136296916c93d3149c28e85231899026e04d91fe938708140fe89c2824b049424349bfa44e151a049c045012526c64df89b1067a0cec4f249bf93f626fc19b89e8a61707942a25309841a151a6b9c6011ae54c1e5158339144d4c16530833914a9225e96f8339112d24a64ac833712514c0e37c8121823a0482044c18b01114c0638283c0a283165c2034baf81c6117254cca991602313c5d79140a5ff2f6c610833d14f94bf626f84dd18114bee53b8a7909b229fa97cc59707fd17c62aa85570be14bde37c86f10dd64bb297ac6f9014b029405181f8a5e701c420152f18b7a0a02977c0af03f14bb62cc824ca5d7004c00e80cea5d3012c067802302754b8e19d92e2a5cf137c973482d867a137c41652e7867a1c141c4812f0a460762972c7fd0f7945060978523228102860508668a5c71bf40fe84df025e188496c52e18c62186296fc89d06762492419c83308214b1637e86212589207629c84f90d2a20720ecc1fd03b20f0296ecb2d083a2cca96dc1e70a8920b60978205071a149441681d98f721ef43a5875903b14b660a1864125294b5e0f384d0a5ab05cc6aa52d383160a0242dc52510b54b462749208a59f11bc90352cd825e4a52965c5b30b954b260c18399059a0dd2963c221044a0cb20ecc1d902d54b168d6868d070e213c359481d901a2072961c5251d1e0e1c0b991d2a58316cc2e652bf806a3d9c7484e438bd6390a95ec2d506e94aee555838d16bd4ae637e86210ccd4ade00d8027019d4ad637c92b3a17204ea958c18f074d431e8638e4ca55f2d0c51e84df16794ab68db83c0a557012c09d52a98dd61bd41a8862f0cf5055626884cd02aa100a588cb2b066e2c42953c3d907aa133258cc21b163123ee47b88fb0ae10b46168832e89ef1a540bd84f6a54b004c12652a3830a121a70cc0c11c314a861c0868d253f1884359523981de07e20a8c4d302a2133282cc0ab0501216e359885390b606a23b9c6fd07160814429929e8297416483290551fee052c3b992388f5305148c5475f8f521d7a1afc68d06bd4a7e1c5833d10594a760878390a53703041c7812f0d6d4a6609781aca2d30d448b45297868a4a3294ac0a10ccd0d961b2827e8d6f149c0d6885b0d6d4a4e05e8aa2a523008c00f80eea51f139488e528d859a437a945c15706654a260a684b6a50f1b34882528580ba49046c7cd8f01014a0e2a281e50a194a0661084df181949fe1a2830c82a30544243527d859a1a0a93cc2cd0d0607b4199526f82860c62936c50f0a12062489752678c7e12e2932c14302d54966295850e86371e7c18d5193905a464c8f052578b22356a92ac05d22aa3772929d0b902b10db61b681f88e731ce40b54121824207e2429c8530f6d49360b690c70ccd490e0ab8330a47b139c3404d6f9ade1da291dc01f012548be19b8b16829716540a5522783ce134a90ac1e70a8d4836100838d1059074e0ba91d523c106be1b28308835b06b40e981aea4030af48ec41d983b206a28fbcbdb173e0cdc53e4089830e02228c5c205231547960c78378a3bb164c5e687730b4946fe04d8668975f05140a18baea37301d42618404a3573e1472a8fa2a3471dcc12051978c82050c431518189ba45ca888c015222145c65a8833d165d45ae19c8a36a2d31bac37a86350cf5456e0e480cca2ab44ac040514183fa460289ec0a7019520fe3ce883ea2230074049510f8f9220da6d9c03700b62f346d98080a203011406550e58412072a86ec06d0805436e0868e00907f20fc333400f8c0a003a86ac53723c943362ba9226833709c40cd50cb8aee495a858c20d21b917761da85dc89e3164c278419f8072067a749c3a124c935561d88d5489f305ec27c424982a60922748c03519e1203e021880e9d1f0e1c9064e8d841a47da743c20122e13a0e10691be906f0f2c41b4817842e205a692c49b1a493a0627d843282cf15dc0b34e6b8cae477218cc641063139a629691ca9ccf08342a04e6380ea1002730c5970805397e03881f88493092419840e1841203840fc4e55895212bc7cf4e538b2608fa0cdc19b19a1394607181f89c9b08140b548a784420f542cf80d0914b22944538570935b080410382051359392e2e180b30a5e10ca721c5e70ae139062a281e503d2143c378845e9c7f) (ReplayFast.packedGroup 6 0x32dc7118d491a3e4d6470584e31c2e10249208ded0fae160c02e8735216a013c67780f70e61138e29b8165091e138c9a987eb10014d662c19359213233ba9acc439088a37ec70f85b71d02005485a53578b6e3a029aac0a30152117a06cc5390a6e03629a9c5350a6e043c23a52418a6e103c2048cb7248237b29a8c33d2529412e38b853e9a9335246458dd69abf070c8814d49886a37ec221844119de352470f41778efa027413c81770e351e8e33285aa8e6300c404042738b26016c3e182732152478a1a0c5e5209647aa001c3110452000c3b485511abd01fe3d18731104a164c2ba866102c601fc2d1834101e217cc1dd82baa69f14ac882534d876e193437d4c69816631a29a3c077268d4d2e325867aa6931c5c2f2854503d21182949c0bf25254d1e2cf8402a3a7194c269519f82e6474c8cf53458c26183c37d53438c9e1bec30984d49f97124c7e55341892e3f7299fc4a9095e3d1a859d0b31bb94cf630486070df5026e103870501360f1299dc1ff071e02ec0d553398d16145c3575337840e4cd61c583c2a1a3081c1be83c29b43037486847219b4207e225bc12f09b605ac39084b6a66706a43a987b70779191e32486470ae14cc68e0816aa65f1c541a78d54a65b1c4483786470c5a19ea995c63f09ba19a242ec3f310ba4ca60f98460a64f051431f8705078a1ee43a587fb10863934903849b0ccd499e0a284dd24cd4c9627283f3082d447e15d80ed0bde447a6aac39f1c3913d62ef83b10a6a1ee43de87b50ff635543b384f5096d439610490e50d9a0732991c02508651a6638586990df61a6c87853219996110c6cb531f805244ba043c64b09a50216043800101094c761cc91f4a637166c37d45898b1242b2848c4910952424288fc77b223e0aa298cc0710801432610383c2826300fc82190c9026145ae8b5907ea62f15542af85caa37f46fc1e241d383fe0e3c05d81d2a62b01441f053138b7e10b2988c3a1261f0d34883530d8e26151a6a7c21700b6353c1145303895e1842692c57d1a4901fe019807e8e5b07143964a318d3a28c24e1c2031385496634d9258a4df0cec93752d18e264b42921c657248547a61ce91e89937087464d413f828604fa97ec3030d920c2297dc6cd0d8e0c3297bc1c525d126864cd89a108e2264297ac5bb08594bc60368e60a5c3212c7a784a509163e62807cfc51e120a2480750e188ca2ff27d5c04907c93b7e0b690e107793b5e76a8ed71f560a2c75d84971d853b5e14682871dae125c76f52df9e06125c7854fa989363c427d2c4351d713ab6756828b1f493b5676a8fa8a2d7424424c8fa29dab0a1c1468ed48a87010c2a14f459e8a45ac7a44f45892e12bc7a252d38af6010425791590c553e4e9368cad004644bc7c952c795a6119456d52b5825e489620e84711f1517de2fb85f0a42f0b348a451d98af2017430b41d9825e0762418c13b061117de41885f6a2ef0d5c54f4fa99f520a2c75a4b23965e2a9c1bf8b22a0170a341438ec49f833c147e0828920153ece1ab800e9c570a1c7154fab9f663ea424b8faaa08b3e4c6564e8b895212447454e598516396281bc5832581184611d857f008618427f2c57b1fc93d967af8f6d092e3d92818c30d03aa0c1218ec30d063a0c2a727ce4f095e12648224e4fa06e126c8184e49a2ee392472784971cad45de8bb84af09323a2a8bbce7f093639ea8b5c4991fbd459e2ff8628a2673f2c7a0849b1fa13e560c7868294b70ce452d4f6780b6185a152c2a525e1185e01a8f672085049630b81249ca300fc7244abd957a2b245958383176536be58c8a3a957b2af41c4837f163d2af6551837d15792e5e10f823300592e3e19d8b8e97272c648b58a46958711945524a3187360dda3d6cb9314611e363d6878d1a112ae655c8aab06fa2b0a5c9c33d260d29c600c8025019d295e108810692534bec97e8c0f09b6305a18cc3191251289e7ca84971f05225e37886f525c118de11a85cc8be31c1c1e24319912e0cf496f41d5823204ea0a6c221043e097a046d16f029a16cc15b85cd0c6e0ab42f882350dd608442a2808d21fa1b34513414d8b660adc2e682ad0be208d40a681d5011b041415682b70be2038c31b82350dd61514366808c83ab097c97b8013003a033c0d3c21121f905360d382b7055a0acc2d98351068a097412b814d063217320a6c3350b6617342f880e30c6e156437582112412151487e84d70a261b3429580b51b5e43c4974845d06160f9c15e9303224605bc72884e5029a29c45cb8bf7028619145c9414d83aa295c5368641029a2e4e91291d883ab2e4c0ea81fd15662b34320922524dd2e4e8998ab317222e4c8dd863f028a12e43fd8754a26719040a1926f0f421ff43a684b902d62fac0978acc9ca32f745338b8d159239445ea511b83fa46ea728d26f03fa45dc8dd43198de21bac1d286370d9e0ab415b85f101c608d42ac8209068a097487e8daf038a46c418c45f78e0e17da68ac6330cf534362c98d5a96031c1c2fb883122352ae61c4837f16492ad61a292c71a290b461a292c702ae490c1688d0c953345249699132945b079c0f98106944f0d1493f825f060a012c19192f5019d0c66981830a834f0adc15685b30de21bac10885cd0ab208d42f891690c6e038c904916f0a8a135c28986cd0a56023487e80b51b5e)) (q (ReplayFast.packedGroup 6 0x14ac21947d98a5610b23eac3d7227e15c46628025043e08947408cbf1992337c02182871f6518ae0548cb68a53336c6fa8dfb1bdd108e2b385b71bde376c6f992351a150256315842319a631c400585350a6e14a43ef90af0fd603646df83d5012a34b410f8439088a370c6e785b70b9a17442fc85fb0d761bec2cd87d50ae114a6005852901ee326412c80951a5914a629c846d0be610e42e685b71b850256638800b08ea14d429b85290ed21fac21c84451b86373c2db85cd0bf217ec04a87d58bfa18549a28d831b8e044c23d45298a5211d2211c00b08ea14e429a85370f6216b42af85b50b6616dc2dc8dc31ad6027c21187db0f9e1f8406c8dbf0faa08348b78c4d0b9e347c947847718b2188462b47d58a72033497580f1221211b420385f309ca1f1e2e787c18e1a48223d8c5390a6a14dc2e685d10e2e45bc0669209243a13942958c3119821794884462b801618ac66987b10b9a17448b782b701991ec629c85350b5a157c2da85b30b6e16e46e18d6b013e108c3ed87cf01b236fc3d88c4d263a300459f8bbf0ef6098c5ba47b1819a4bac88484028c57002c31585b70872370a315c62b0ba245bc29a80c1088a2b642958dce8c5714d459f8439088a370c6e785b70a561742294c57508a5141601f822e89df1c44270c64b0cf10e4605490d6837b007c09d41498faa376207fc53709dd031622a92f28017160c23a80ff018a15642c28dd31a5a002c66984391b860e446d58d450ed21dbc8578745101203640de8dbf1b9605246e3819f1a06138407880f7193201b4271c40d23bd13862c28d2d1ba636ac6a287690fd61dbc3a2876d103e1f9c2b9853908da17cc92485350a6e17fc23d819f0c4a044c68186611b060b7c6cc43919ba61614696800b19a615642b986cd0b9e114c04ac5f30872370c29c85350ed21dbc85787e71012036423681bd1b7e03dc05f8dcb193210349498e69167d002e2c28d2d1ba614e40058dab0d9a456c2e780f10be611b43f487710202376464c400b8b0a34b40058c99020214e429a80cd21ae071404a80a9014e340c6e18d6b007e16bc11887d90845002e2c28d2d1ba6155c2b985390a6a37643b4876b216e1fac41283911b86002c23585a50a9a164c2118d53013e1f046b5400b9ba616146968dd90ed242dc2ab85730a7214d47b386171aa6002c3e087c708450e462ab839088a700ec82143919296138c6e341bd8a6e197c27084a7091a340c3d88dc6818b03fc6e980ff1b9e11d42b98445086e334c6e18585015234b42298dcb018a36fc06c87d7215e1cd441190d7193200d402e808108d63772062c5851a5a15642b980c5193200d41c881bd1b3219846ad822f0a9e48a20dec5590722161469685351bb21da43b787eb102a06f46d586ad08e614a46e381930c550e4624984ad1b8e48d468141bd8b0a34b42ab90f308aa330463885730a5e340c25693531b8e141425d862b032606f41c8811f03f2043403a8159063e360a315c4bb0ab249cc897452f8096357a062c40d0189114e07f8dcf08ea14dc32f849f09c220044028803215e1fac3f18813106a03642398dbf1b8e03fc6e784371b8611146698cc10a06155c879845318e211d42ac85730a7214d431585290d56173c2f985fb08da1bec07884c70a5d18ae293862a8fab1f5406c47c98152012c06547258152032a07fc4750e4a03fc2b98585088234fc0218c670a861f2470745438a6e128c32f854307b91f262b9804319de380c2ac92350f92345a633c0431bca036485788508a5f49ec89740ff888603fa0a4c4fb0976120207fc1490e4a11d42b9852f194a125c6778473005e00dc02087ed0f9e036421a85850aba156c2ab8c67191233cc6988d3500da071405490f3005a045407f4ca5829214bc2ab85851a72252c21a8d348a873414270452f8b0a32fa0a4c72508ea110c21a8573008633bc2ab81490b9e14bc2a180cd038a375c02187c9895e0f743e587711b79150e2b9804319de15642ab8cdf19b63a0427d8023090d14be2f98573008633bc2ac853901e211b43ef87e90fc242bc3b887c501b20f7425184af1a9215cc0218cef0aae37643e4894b020232920a4c4350d9a150c2b9804319de15643e4852f19be333c27d913b18d232ec66284af029114be2b9804319de155c4a590f10a5e04048818ca50096376487b8d0e8f93010c6778cdb1bde04046508dd90ede1f241ee8e0b895e37ee3968d0a8a8715cc0218cef0ab2150c66d8def019a49ec29784868a8715cc0218cef0ab2155c6fd8cdf199e13ec89d8c691976331414384af0a8537ee4a590f12146033264acc951bdb1b342e74dd79a16252c6874d4999be32ec66b923519c5351e30082c69a8713ec21a8df88e4b1c9423a4d1f8a7214d429b8c0b185231041f984e508211c962b98d1f008633bc220872499df125c6774d1f8b0a350a392c443086a1c92677c3dd217611ca392c55719d6386c6fc894b1c0d11ce29a85370bfe11ca062c5551ab243740368c710aba156c392809301c6030c10480c48f8f16bc6b547258202352a07fc04521e21154054850101fe07e2271c5ff0a6a14dc23d8109021e48cc68144759a92347c29a853709c6375c0208443088210d46778e1f1bf616dc054894b1c16043c24c84750e4a1f1c1ee857f1a8e013431b8cb7856e032a271d1751f56) (ReplayFast.packedGroup 6 0x14a434c87f1a13233ac21c8df88d33001c6e9462388ea1a641f685370fe2102431147f188b62ebc2f287ed942211ac6214623800e11d43118d431ba5140635185370a02189c2958c090fda11d431087de8fdb14dc60b47df8a6e3062280c6a30a020fb43ef91d71c811f7e3518007001611d429c85370fbd18ae29c85350c551f96295930b24b11a8e27286a300160f7c1f6800708ea374c294c441092e110c21a84af0a511f666028621180d1a8e27384e507da135c003800b0a7214d43f2853b17fa302c4b189650fb214ac1d987ed08b613041fe86fb0d3f1a7c35185708fdb002c3f3c5e525951f9600384d709ca139c88287d88fc7179422f43ed87da1f8a3eccc0f0dc2075c36b8a770fb22f52168c3d70a7214d4050833b067a2f645e98b8d084a0b423f1c0070016386c22084451ba6458467544278a6a14dc27587130a8a45941068c1314062b5c21380bd0a46339c8c18d168fc314dc29c84e917fd1f7e3e78c268fb70cf405042d18cae0b42050c6e103ae077c36b80a08fb30cf48df47d381c611823e7ce1b095212b46e98d1b00a242b2334d3450901140629b8535220a2fd426b800708ea140462b8c410a6a14dc37081df0dae188462c916f152a2bdc097833d218e19a2280c5350a6e13a460943ed800e002c23a87cf0a0213ec1f646998a7214dc274852b08e7309c619862118690fb631185390a6e37a47038699081e374c2bd849719de11cc00083ec8d33381c3118de90a7214dc2098cb30d32017423983ed8fa60fb2311c409081a32cc6e98e07006e15ec67745018f9e140400384750a7214d429b8c3108da14f42748c57152a188462c916f15ee04bc3118c5508d6286c071808d08c210340d38c7b1a361f5685c92aa8c47140429b853508ea1f3c23684e918ae188c289841b000e002c3ec84091ba6330422187d48fb314dc29a85391862218405687d78b6e10ca3e7c5010a6a14dc60984fb0a02002c1ef87ce8fa3287c3108a1c8f9f001c23a85371c0e374c24b8c088c4f14d429b8c128a03001c00585b70a02189c219801509ca42b46e946278a0216dc29e86270f8b02c421946278a0216dc216862709761f140fb86f908c11f1631384bf0b6e07e40568e808f87302c60f86211839189e280800708ea189c32ec53509ca302a280c5b7000e11d427d85010cba15ec3e184270a7a14ec2968e070f8a001c7038c7b07ae002c3d887cf0ba607e422a845709aa4d0c67b47cf88ea15ec0178cee8f8b346c0208cee8f87001c2db865d21e6110c67547b1803200a409d4699a2c6381c24d8d1a8c2f03dc30b465d800e002c27283df1ba518ae61b86211871189e24b8e068b1b012420b446d8a6a14dc62040d99a421f5a04acc3109ca3002003c4750aea002c003809501b242d470491c7191600bc0248cbf19c632ec63f865f094e05948608083001a48fa07fc7130a7d036600380ff1c12036207fc00b0cb903660038c8b000e025406c8445016a002c23a90b522ea005421c846d0b1a03dc05f8ca9190a322407f88170ee2202a2c6c5370b1a0fcc0d38a108b1b14e45048cad25a237cc32f8c2c88db10e400a846d01ee16346568df3094e342a2c6c423016a0fcc29a8537034e43fc4fb8a1b0a6e14b429589cb143e1b740ee81d70dae14dc1c689bb0a8704bc35a446d9952129c64244239a2e129c70743dd893e12b468941498b6e15c206cc0950016105c1ef4095801611d404a90b51c1245d48e38c8b246200bc204814907ba126c25680d8829331fc66b8149197d03668ba8409001642d400a92311916471c70480d908e90f7629b8c851a0e03dc94240d98846150c21c80d90fae1f443b887e308da345c68793571a150256005847507ba42d400a802f009e0144024805322ea102404a8473084603643eb87d10e6a1dc43f1854308da32ec2c68c8488db14e46ec8817195e31fc05f828d08da17cc64a4543997e34e469f843926ae34d2211cde519ae377c21c93571bb502563f987ed0ee21f3c06c80951bb234c21eec00b216a013c0248053088a32fc63f8dd90ed245d4857840901b2335a04ac3df08123272003c09508ea15d40058443088210d43ea862b1bea1a642dc83dd0846001c6d844238a721b348ad85cf01e217cc23643dd8aea1f7c3f287e1215e1fac40387c501b2150c23980ff07ba01042114543894612bc24b8422800f35c42ba80071bde382c2ba8d71000e37bc31387b10a860f746f987c3215e121406c84bb1bb51ec602180411a6a0ba4685462786f635c42ba8d89217a18041ab87b11be6197c07f8627100620d23d8c537177a13945e34007892e33bc239804300821fcc69a8d0b0f360ba40038d888d3331cc2ba85cd0ba21c2c35586bb0d3217f42fc93450fb637ba34cc5cd0bf217442e6870b18e615d437d86991bde33bc01b80431942096469a46998ba214e41ec86990f62131c25e86530822257c2b847b18a7214dc3d88bfe8d330f6429a853708b6117c2cd84c703de15c492c89988c5715d41eb85b7198243cc2e685d10bca1c2c3158019005e01340258cef02661a643ec894b268a34fc2b8859b18cd1f662958e028fab336c6318ce70b6e17342e8870b0d561b3435d8ccf0fb21f543f387e98bf21bea3f3c5fd0c1e337c3edc49708e618a43f888388fb31c2c63185e30df6166c3ec8461015a))) (q (q (ReplayFast.packedGroup 6 0x14ac289930907ba43fc235842b08da108c62891c9182111b65ea91c917dd10ae56a91c915e1108e0ee86d70fbd021e05083ed07f614fc29585132612482487f853903ba1b5c0438be1185e2b843ef8a08810f0fb41fd854703ce028429f852b0a264c2490483dd21fe001c23a8539084639ac043869908562fa461f8aeb0fb62a2a215c53903ba075c36b862117ce2ba45448ba7071a0cdc2414423885611d400583ed01420fec29f84230a8e07ac0f381e50a560f7429c83d509921f6480284ef0d3e144423e84c708d913be4be8621130113261f684ef07b911b68a386fa88570fb41fd80a10a7e14ac90483dd08ea14e4270869908d61f42211c4fb0992458c2c643fb87ba02841f68007001611d429c86e90dce1c5c953846d0c5617dc733854103ca079c108850f0a1a401426983fb0f86132421587b108451f0e61586e388d628222fbc3ed014211b4386871721fe001c371853903ae14b42fb8be1185e30ac3e18ae08bef14e423a87130e1a11b405087170fa214b42fb47d1987a188461d45f788da1c3438983ed21fe001c23a86e30a72075c3e88be9187e17dc19e8a8a8fa31b8c29c81d70c422f9c57487c3871a2c0234cca0f0c422832315c3ed08da001c23a85390c5611bc5fe462b87da11b4003800b08ea14e4856805108462ff22a1c6eb0dd2217208dc5610aca0ff408d446d80161c5c386925b0016001c1ee86eb08b60fcc23643dd801614e429b83dd0a861bac38987170e1a30cc62d846b0f8628722a1c3ed21fe028436e853903ba075c36b85370a7e4c24289852b0c56309c5f18c3515c62a0c1c685428c5702841f6853f0a56144c984920921fe077436b85370c5628445768c470fbe2faa315c3ed0a8e07a4050853f0a56001c005847508e613243f3845e88e7458c21143dd81420fb400584750a7214dc23986990c4218ac29f85470a5607a461a83dd08bd18ae23a86990c4211cc05083ed001614e429b87170e1a30d4315910907bb0f7426446998a7214dc61380a108e60fb400585370d321c5c3868c4308d628443e1d25b22111a6629b90ff17d607740eb86d70a7e482498485130a5628445768c47017a2a341c6833d255911ce32d80a107da11d429b86eb0a7e482429584730bca1fb4315c65b0c421f442358c5c8847384c2538d1a87bb42d402883dd084613ec2c6c58d094e126c6ff458d9a26123468744cd8b1a42d20c4c189005910ae23f847d09f615c4215802d00a20f7421144c98992128c24f848d1b9e13ec6e344c99b96125c2548dff09f6383a237c6991c25055623e864f02a9046e721845b08c210940f991d30ae102861f685350a6e028408d846f18b112c6986864b25ad046e05083ed023611d425884d1099a079c98684c88a5346541e044c98a6a18ac1f987c289630fb4374853f261202842994483a43e0b468c683c0823f4c8c2b840a187da43fc08d8007001611d429a916f0e1a14fc90485470a26079c0f4811f219e1fc4268864b01420fcc16884c8814314e429a8be518522b945428ba5186e04bc19b84df0141047e0f481e50a7214d40ee81d70dae14dc6188bf518822bdc50d8a9508d602f462a91bb0bca1d4c22f87b718d228c45aa90d1179d046e1f685350a6e047c2588c5922de1c34620848315ee482400b80230236286c54a80c9025e02f465d44b187da14dc29a811f08df11d40f0871318ae188462041e1a1fe14dc29a8bf526122bdc1c681e10ea61edc74341e18a6a14dc54a81dd03ae4514620411f87da047c87f800708ea14e429a81dd03ae1fc41f984c717ca30a40f0862b18724c343899211041a14fc542833515ca144c097838d2665078629a8539023e11d4005800707da1f943f883f3185225dc87f8be5098e11bc1ec81dd03ae078436b916f0e1a0344572853f2412151c2898a0b03d61bec54280bd25ea04bc8dd85290eaa1d5c3a987f50e7a1edc25880f902d20f123f8d0ff0a7214d43f881e703d2083426980870dea11846148be5186e2a1457287db825e137c3ed47f1a61a151c37486eb0e1a134c994862a8fcb15843f285470dd212041fc81508fcb14e429a853703ce07a48028c3107ea17ac23047df871a1ad605e8782823f14d423a83ed0fca047c26487df261243fc003800b0a6e304c27782d18a7214d429b8c13181630746008ad914f6179426f812f05a2117a264c6b51835047e90482110dd61bb4389870d0a82047c31585330906121c88484610ace132484e81f88fbf1c4c3ef47e587da11d429a81e9261a151c3efc70d0f8518ae29c85350c5630a2351c5390a6a1a8c60080e30d6b11ac50246a38a6a306a34cc4a31ba514060c7918888db0f7c34c43ed87da14dc351846d09d214043e786b518111f3e31187de8d6b11b42748007001611d435a853d0f9d1ad623684e90d4614dc53c86a308da13a438985011d1a15143f885130fca1ad41a7837b07911fc629b8ad68fcb11b427485130d4614dc35a838d17ad1ad609786dd03ba075c36b86b48a0311b427486a30c4d11b635184d7000e11d429a85370a02315c2368a950c4231648b7870d15ee04bc0508335067a2fd410983a1079111ce29c853708e5188e38687e48a030fb428086230fe2370c2208df48fe310d421b8dce8d3337e421a8dd28c470fb4003800b0fe1140628086a307da001c00584750c46) (ReplayFast.packedGroup 6 0x139400380a1001614d4605852b07b9046e2a381e703d2449498490ff02360284289800b0a6a2b546058bd50a56108c608411b801614d41fd85472412079c0f481eb1426021c08d43fb8016197427384e509ae0284289800b000e186c37086dd0dae3a342958ad5140229dc6078c1107f60cf41598bd487f7199c42088210d660e3c59e43dd8b02078693580068143002c29f916501421394500854503d202841fd853f09ca07ac0f2800b000e14d460591db12c611ac60685810bca11b2050c00b0a6a14dc62091650016028429b8a10814315140f291db001607ac0f480070a6e11ac4c18c43181217949a48581267a45e422f400b800e14d429b800b014207848b783dd15ee14ac9a79165159a272c517846b067a2be42f2858108f50f7600580a103c211d4003861b084a1bc42fb8545220a07942c691db0a1a182c897802907b91636370853503ae077c36b85370b1a4b3454a45f783c211f63638006884b0784050800b000e11f419a84250a561b2c883858c884b11f400580a103c2196c003853f0a8a44140f281e903d6117c230933d09d60f5c1fa80870b1a1a6c212850d263e15c22c6c5350a6e2fd419e8a9488fb021c0f0800708f61b1c882447b83c2002c00385350a6e11ec5fa8951129e14ac31184c9084a1514303857103d2166c230447b8dc2028436b80070c36002c0f084750cce21243df81d7078911d629a853709ae137c29f852b15290786050865b0016001c29a8537010e18e4304860703c231647468afd08ea1bec87183b3076e2f445fc8bb106fe0ce423e41e1800e028432d80870c72181c304800b03c211ec29087e71d1a1b8436b85370df6438c1d983b703d62b045668ab70a8e4a8419c84d710aa210c95c447b800e028432d80870c72181c30586090bfa38fc29a853708ea1bec0048c7518d6044c23d87f30f360b241658311070e11f663682f318dd078600380a10cb6021c31c8567001614d429b847d07da42d40f08015009e01242048433034e116c50d85e508d6315223ec0070142196c04386390c0e182427785e50df607dc638847d1982110c63144ef8b62001a237c12f08de4a541bd8335220d13361a1910688b3182430590a0884f1efc1e140a18016001c30d86dd0a6a07740eb86d70a6e0284213854721fe14fc984920903d207ac22c84cd03c218cc62c44cd8a26002c003861b0dba077436b85370a5613bc2668a2f14da26ec1c691d1243d133600580070dba07740eb86d70a6e133446589cb08d62be42f288610c5e134a277c0070a6e267c50f846b18ba1794430933d09a7117c1fa8148899b186c237838d071e2cc222ccc57152e2fdc57d852b0856317a213c5350a6e13a462b8a971d1a2bec291812f084e14ac2a28d1703ca46cc86244278a6e2bec54b861b0dae317c94d8b588143002c0508e8d084e1162264c69b0a561bec241c1eb0a89109e003861b0dba07740eb86d70a6e305c56b867514f204bc24187cf183214ac213448388de0dec1c6910717ad116674680070c361b740ee81d70dae14dc87f853f0a562f5c56b8a79183210ae1c6846e8143189c005c535001607a421580a10a8e13942738c1c88af133420840a1801607a42a384d709ca10ac003861b0dc214d40eb86d714f6028433388490f7e0f1435182b517b110ae00581f703d2001c215933d0a8e139c1ac85448857002c0f986f508b2134c27386f5001607cc22c84d5000e182c22b81ef24b2021c31c41518aba15bc31c400b8016001c27284e707da05442418461097610aa241c0070bca16c223ec45f08eb021c3f3446f8a4a47448a2415188de001c0a8800b09ca3a3426b861b0dc2075c0ef86d70a564d3c2a2916503ca431425d934908fa11ac56d8a7d08ea2f6a23ec9c5136a27c423ac12f26a111be0a8800b09ca139c237852b0a8a45940f290c509764d24239cc2108d6281a237c00b02a23a3400384e509ce186c36b8add14fe309494d8b428857160431c933d18ea31c424c842a82a3002c29a815108ba0fcc2738c1d09ce135c003853508de29ea0a8c00b09ca0542237c0a108dd0546003815107f614d44b4814881430cd4050833d17b2084c17383c888df14d460e80070c361b8436e81d703be1b5c94a8667025e210456c8821041a45bc2a28c1f0a261aba1fdc5eb07fa11820a8c00b02a2139436b81df03ae14d436e86e107f6001a215c60b0c1a17f429a8537001231d46358c65022611ec17c87f318da1e6c6ab43fb8c1a159c26b861b09ce29ec60e80a1252a199c094812f10822b644108631041a307c878909d0a42378c3594151800e182c306800b09ae186c37086dd0a6a1b5c22f845d07e6139c53d8c1d0142199c4208821112e307c29086ae81430cd419d90df1739002e003800b01421bd40a8860b242a13420a8c6f5254e05441f983fb07bb021c72140a18016001c22f846101420ff41ee43fb8a6a25a21f6c58707bd0f761eb80070b0216dc08f414987ae16040a4400b800e002c22f80a10a7e13ec258835881434cf4305860703ea1342005c00b010f1604003400b8bca14fc29592ca800f11d4005800707da021c239846e810f021c1f683fb0a8e07ac0f481e7014248241ee800b0856046e440887f023611b437a8e4308fa1342236c69f0df6117c32784250ae110ae04383ed07f6151c0f480a10a7e)) (q (ReplayFast.packedGroup 6 0x11e2035c001058634ac0048219076a0edc1dc83b324ba09c46e2803b07a201ac68082df05ca0fc41768d971b5217f42b38dd504fe15f41148d690ed21db440f814709de09bc58344ef87020ce43124147876e0ecc58783810c4a086c51b406b876e0ed492e8dc507a20b0c69582710076209c00483b3021e353c64b825d00d6365c0a38b19026220ac0ce92511ba9051e1db83b524ba37141e882c31a560024138803b104e043c6a78c97028e09741d98b0f00021bb437b867b05ce18cc6d483811635051e1db83b524ba37141e882c31a560024138803b104e043c6a78c9704320ee41d982290ed21c6c11c8b0704ba365c19b8a3480030b0c695800904320ed41db83b90002051c6808133007e209c0028b0511ca08e411487690e3604340878d8124ba37120a3c001076a13bc1d98b1d028e0cdc51c4147800200241dc83b509de2c1411c850f104e08641618d2b0076239411487690e36051c1d98b1d0252365c1a882f91ba228e45938dd5040a1c1432f93308a1f0ed400084ef00120b0c69586f30dda33441388d810622365c12e806b192e00d41788da9001e371417c872d1baa373436786ad165113be00484b1000a36a41388d81062213ba000c2c3076a0edc586800504e204cc0008d80800b0b0c69580b5249e43ea000c005076e0ed458684b11b520b0c695800905fe0b146ea87930bda42ac00084c999460902002c3b7076a2c342588da9099200146c044ef85e2365a264c3b5076e49741728dc5021e3402002c2c31a5600140868d0105fe37542be87631a8d12c61618d2b050e11e69278d68858700242588d8104b2095c6e88c971b2e164c02d831104821ddc3cb82c3058a0b1c08686011a020c046ea42c388f249146b480091ba2164c2588d8104ae365c1888259192e016c12087770f2e0b0c1ab8da905fa38046ea4479801237442c984b11b02095c6cb831104b2325c02d82410ef211e410c83b719a2379c41384c905861c9c1e788e11b82098c85f8d68858700246e884b11b02095c6cb82c3021a34041808dd50cc215d423744c999a2209c12c8de7001237442c984b11b02095c6cb8311192e016c120877904320ed437683b70dee2484393810d1a020c046ea867b0cc22e22258c4b104ae365a23cc25700120edc1dc83b31b2e11e42588d8106222d94581837d1b52096417d8c971b2e0edc1dc8d0102c6292a258c009076a0edc92e827105d60ba46e288271baa34041e8810f093600e423e8259192d11f610c805b02c6486223ccd97076a0edc1dc83b316c62da419b8a4c88eb0eec5c9446f8b260c442d3882321521e44120800d0591116612c81068857014c2c444258afa498c8b343dd8d8e1b2478341df821e126c2ff847883bb15e474891a7149d075e6b7822c831b083488e4155830a083429681ce812b145c41e40878a32473a005c80d0ff1001e04385370a6a002c29c809502aa0634005800703ae08348b78e8d030a1164373850f0c72155c8798e8305fe07320ebc155010e002c00381d70e1a1a6c311854507ae0794286860b03ba077c2c086c91f2632b42db84e5097a0094054857107ba132423a85e3258e148c68b819d19cd077e3058587216a0fb400b84e5225d07766bd8cac83af05540c680070b0216c431c87170c12182c941418d810e002c27387e082ab021c00580070c361b8436e853903ba075c0ef86d70a6e14b42958155031a139c5ff418d8a5606321eec00b0a722ff20c6c3dd000d055626b84e509d230d45718c27150630cc237842b17c5021e87f800b000e186c36e85390a6a07740eb86d70a6e021c6188be51802055423e8c39031a4c3494784ee831b2a141068ae5085630a20aac539001614d487f8be5000e186c36e81d70dae399c29f8a8515ca1c4c3868c37084a30e2043c0870bee002c00385390a6e05542b0818d03ce12c4571900515a512c632e90ff0016001c30d86dd0a7207740eb86d7096240145fe8c0717a610ac53a44b18cba43fc00580070c361b7429c81dd03ae1b5c29b862a82ab17dc32e90ff0016001c36e853903ba075c36b85370b1a05545f184b115c517de2968e66896330d4613861b0c4d055600386070c16197400584b109a205540f3928f0b61163632e90ff0016001c30d86dd0a7207740eb86d7031a08342c68981118622844a2842b12e1163629b86d703ae077429c86dd000e002c2c683d90cba1a7c2fb85708cbb1c34295853e8bef14dc36b81d703ba14e436e8007001606340f590ff0c3618e438985f70b661bec325862b984e2f8c61a862788562a0a2fbc713041a08440f5800b0a7214dc57189c70c9611ac37d85e115cd16360c6820d03ca43fc30d84d30c7212c46138be3186a2a0c2158ae289a714ac862418d8a8e150498686c10c7106260c6818888f71b242e844759b7236ac2558cfe88db47543594425867a0e3469393008017002c38687170e2613ba211c5810c710fee12e841883c308442a0411b82360cf419c8a5e823729bc19d8b94814316042e4400b82360284289800b000e186c37086dd0a6a1b5c29b8c410a56311c0f08c4308d61abc6048a1110aa4b449048843151a311426b8667067a0acc5f541e1800e17942c085370016046c29a8c41014214ac4c18c0907f64cf40f5847703c10fee2f285810c7213a423b81e909a6115a08dc11b09ce) (ReplayFast.packedGroup 6 0x4a2a116c6a506f1086e2c98dea833f016c529419d8b3e094486f824c832f4a4c4eb417d8b7e13fc21940b38166170c1404177a68a121a09ac4ff262501fe8578b86801f05cc1c381aa8007003c6c6925f1bfa07d40fb81eb03e205dc70a85ff000636d417182e505b634ec68887210afa00fc24d90430eda207c8668e10800701fc09a837b02ee38540078d8d24be37f4001800103ea07dc37681eb03e20edc37b83b319c2322c68881cb021e00e40ce819f0e821d0c3b685f71a760b7492787210cfa35d43d6828b012e09ba0bbc00f1b1a000c00083b5076e183416c815f802e0f9209ac37b001e3634001800103ea07dc0f581f1076e0ecc0af81350b1e0bb417081770c6633846888721033a1eb4559413582be1aac1bd8003000207d40fb86ed03d607c41db86f70766322c688807f19c2072c0ce8ab3026a1c8433e87ac82bf05f41da83b70766057c5c28385161d057e1da83b70702057a0bec3b5076e0ecc5cc8b8b06fa2c6a0bbc58f05da072a09ac00f1b1a497c6fe82e105ba0b7c70a8d3b1a4a3442084c257060d003e0018001001e382469d400f8462003c6da81090012086463b81f5076a07dc1d481eb03e20edc1dc83b306ae239458e8b05161a0a5414b8313062a0c4411c872104ba0d446538a391c222c9c01a8205045e1c143b483c50f721ef43da874b03c61d9c0b5809d02ee065c085869102f904261438230801f003c69d81eb03e207d40fb810905e21c8417f8e150afa04d49278d7500120a2467081c3019a03c40808f67194d04d637b86ed0cfa0edc1d981468213000c000807f19c2160c08483cf1be216dc2e886cd088a3832084c07f19c2003c69d924f1aea0a2404b80030002160c688810d007e002410c8d4f194e012408482f31c2a205c3b4871b00ca378420590ac821307d40fb86ed03d607c41db86f707661c84340814680ff000c8e38000801f00240fa81f703d607c417e82fb05de38546888721021a0c44700879300120ee412c8ca700fe3842001c00903ea07dc0f581f10796000c9278d75001e00f404b81091a2204d46c6810d04360bf41778e150e4212bc23e868e843704d46c681091a22003c05a924f1aea0ed40f581f11b6a072c145819d22ed04d60848d11001e02d4001924f1aea0f6c0fa83b503ee1bb40f581f1076e1bdc1d982eb24be0b741718e151e9e1c8433e8db5039644dc145819d04364c1a084c00f0006493c6ba82fb1b6a0a2c1748d8d06ae00240fa83b503ee07ac0f883b705ea1a62007c003249e35d41ed800903ea0ed40fb86ed03d607c41db86f704e236340078db506ae042418082f50e4219f4188866317110426001924f1aea0f6c1388d8d001e36d41ab800903ea0ed40fb81eb03e20edc688810905ee1c841888a5502c61a3a084c3db04e23634688810d0006493c6ba800f1b6a0d5c70a83070c0212bc12d82cb1c22329c8878798801f0f6c1388d8d0006493c6ba800903ea07dc0f581f105fa0bec1778e151a221c84257879480070f6c09a8003001e0bfc099400f800604d421e86c90b021d746f84003826a34ec3518d8d008615fc6da8003088e08c4146822d0ed21e443be809706ae09e400791150aa237f46f882cb0c1613ec0848486800734ec3518d8d1b6a04d402183db001207d40fb81eb03e20ee4670813323da35d41ab828700060be43904447888e383209ace15088604d2118d24f1ae904d669d83db19c204cc1188db5026a14bc706843b1be108c61dc91ed1aea1a8c6c68601008615fc143823106ae1da43b6800f0efa207c6fe91151be216dc660894b0c56426c70646a387b6110c1384699961a0c44390468f84b2329a315c497095237f427d8e0c8c4f185416c462581821e0a2fec5ff021e492a265c4cb080d17de2be883a8b930ebc0a1874e8b4707b41ba458d8e0205d428f87828b1313a487f44ef89de0acc23589b88a1f1a8495e40598aee0162277c2b5151d132613e80ab81564bba258c6330cfd122e326868088f3393c7b24475824a24121f8c40f23850f46795901305123f721aec25324850d6e10291c0867f195c27542c98f3620a2161c43908863f2215fc6611e3d066e0cd8cbc8457494c0fc42298ad615742e8419982c23bb421a8ef082c3110c21c902e828f11d46d741118aee3f9206dc48b09463cba035c5690ab61722031d16f0b9d0016167832a8003000437681eb096200146d48cd1026a1512000c001058634ac638800907520edc1dc83b300d636040a38b03161e018c6688133248a04a46b4835706b60a546d482ff0386375454e857d0c02080411581a50ed21d443c8873702220b22031c2c31a5600ec11487692152018c006814709920022031c7690f220b0c695803b104e0ecc1db8147161e23841dc8b0300d636040008009043231c41d482c91a9e1c6c700854b0a9e1a3c3018c9701b6018c6ea825d1b2e37449278d6906ae05846d482ff1a0105863b588250eda1e941ad829703320cfc2d181610e0e218a0ccc70504361b9409881990e9d051e0358d8100020b0c6958c7100120ea41dc82bf0622365c0a38da905e20bcc68081331baa00fc41388170ed209bc1e883cf11b6370485f8d6906a20d6c1ae8297052a224c47c82050e0a465a1e8c2c31a5600246a7825d192d09be004821907720ecc4748b0704721c6a0a3c00106ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65200dc027004215b41eb83d90192006c221802b1e420d640cac4971e4d00ae0d4802680370f5c1e980c907b2419c8b78027004215b4015801b06b241b424d813b1ef903268b78027004215b401583d300360f6421a843903523c441ac8f19093604ec7504027832a1f0c01383d300360f5c834916f243a032479184351e2906a629892b6832b1f0c01085130a461a3a035d0411ded00863e188ef0d3201ac3828195132e0f641eb8021126e14044c480270ad206a4464860b236106a60ba851d07121892035c06b0572220436e81a8832b1aac331419183ca1b9c2a240218cc60654010415d840a17c2010c3dd0e1a0f541eb916f004215148b281e908ba05748828191110206a62338972832301ac1bf851d0d32133c2b6855b0ad2158c18c8087114a1e6445140878e0a0cf40ec40218c561f3c289916f07ba1a5429a83ad0d320f541eb83d90042118c35183bb0e0a021c469897b0632107427c899b13421ecc31f9081089e206a043c02108c618ac289916f07ba15b415886cd06b2021c0aec8c508ce21ba043c6990d461c14100837f010e1ef41e140218f9e144c0138355005645bc0c883dd02ba245c45b86dd121a13e4408875b004201ac70c88dc8043008487f415d8f9e144c0138355005645bc0c883dd075a1a640ae88d30dae1b7446285df103a119c382886f00d6008490d415d8c561f3c289802706aa00ac8b7819107ba05ec29a870d075a1a643ca806b0e0a08041bf86b50dba0c641e0897509f2177c06e8811103a1d3c3ad87bf0c7606a40ae930087831c1441e842710210c66035837f04021a64382817b07aa0f64482831907821ef43ac87b3035213e409788a28d6b01ac1bf870502f60eb41ea83d70d6a48245d7897b0bbe207431f896d09ca266a35ac06b0d6a22223cac55b0ad243fc2e680218d9a441c10983b30ada008401385630dba0ae42fc80ef0aa207e419084c50cb118ae3e7851322de0f7434a8535075a1a644c888c90c561b744b984f910221ecc3ad87d11222177c40d84670e0a1e5444047d18d463864477462b8d320f541ec862a8f9f17cc3e1408786fe1a541e983d90eb21ecc8a880870252126c8a143dd87ba1f0e2ad85690b990f764c4869911ea1b744bc83d507ae45bc468817307064adc29180c107ba449c3e183a10d9a01ac90e87050e8222123e1c3d307b23bf424b8f028f4b402c756479b88e24a22315c63f0c8218aa34cc79b0dba25fc4c9856d0ab60f5c1ec87c3243a486c3d2896f09ca26743e7869922de269431c841d08e2421c22184af1e4207147c547cf8f361f0c90d899312de13944ce88ab0dba25fc015801b07ae0f6446a813b025e1f3c0ca922513491f3e3cd896f115623540fe87c3243a0f5c1ec89ab0a66140449f838702e61f3a3d2c7a5134a065433147cf8f361b744bf82b1123603741d8921b0a72264c27288ab133a47348a247a58f361f0c90d86dd12fe264c1e983d707b21074833896f08e21e923e1c79b0dba25fc233888a8f4b13944ce479b93520f541eb879b175e11944bf479b935211ac445479987ae0f648414395872a1c823cac2b900d51e4e19e920c8f070b341834777870e453a14ac64124de0a5433346d787aa0f6431f86410dad1d8e1c6858c899f133c3b1889f09b625923b1c4d70dc1133e26784d70dc2259a267c4d7254e1ba41ea83d9242a133a359c68b0e021aca3a1d1ef1d1d1d0605d87828e5b0bbc78947278c9a0cb2390c18306e11bce0f485468dc30f4c1ea84108b470b34196832b0dde168a360d0ff0575165624b817889ab16548b644779f3a1264845415d8ada156c2b4856307aa0f6409e815d09aa2292035c47700d62574015801b07aa0f5c1ec870d032a25544a1920909ca25345d7916f113a04ec4a88947256a22fa23bc6a308ee0aea357c4d725c111de36e86c1128d01ae035847712ae0f541eb86ae88ef255c232894680d701ac45f894d0d32255410686ab0ada156c1eb83d90dba251c20e8943251e11dc4a889590c7211c431090868d5f2ebc235887880d71bcc43c806b12b24b444a1406b8d5601ac36e89470dc225341ec83d70a0224bc35189070bbe14e429386af25891bce355806b0dba119c4a346e183261aac233846510f2255c299921c8dbb0f541eb8690832b14ac0ca46a3855a1a8a1d1c20b074644c2351c2ab0d451b5e45c890511991b2e7178e2b1c4d06561eb83d903291b062338878801f02f400746af87aa0f64320863f124a24144a846ad859a0c12351c2af10f2118c4a3846912ad1a66296869888c717bc1ea83d701da118a347c68f2396230490e886f0e2e223c882853f040622fc26b84e909ca2354466833d264d1a660c291da8d1f1a3c46446918bca116a347d16f0cc7156c2b485d08c57249c48289848c170abc14045f78c2612022e1c62109be4b620d7c1af0619163e37d850302ed154636186bb0df514be31a867e89df1af405b449f8702488a23ec4fd0d5111be2f292f0888f16cc2da86fa887b11042228f128853029491c43a9838a399a1bac71326110c5637a86eb0d0109be073826e85ef3e1c24f8f8285df036c79484971e690b76140827d0b820dd2165c8251aa10a5e2cd864b080d038e8ac862881bf038c06f8430852b1804165427989de29aa137c42908bd096e2f291408473180423742318cae) (ReplayFast.packedGroup 6 0x3541d8855d0ad623cc45888fd11d6239c29a868b02ea07fc74385df0e0203243da813d0ece18ec18b86d711bd1c5603a8e5e83a7147c0e946ff81d600b2370c7010716464a2d5c3990f0502a6054804f019616a62c185b70ab5165e37a86eb0cf515262d585490b51047e2cb931a8017002c0d4401b8036047a34fc01b0d3d062600d81888303006c0c046dd80364cb2323c01b0c8d1b5e00d8ab48d6f006c5cb408980360222358c01b1c851abe00d920e8bd3006c2f446a38036471234cc01b20dd1a2600d914681a3006c06845d38036174a016c01b005915c600d85708d0f226c45e812f1291180e1d088fc827f180c09f4625840a3b7a2f3c1ed073e0e842b782250052087c2ae80190c7220c22c6c1f10df508761c7821c8997081c1e242c18e020b020cec0770339053e2cd84ca822315fc0884005829e00122b6c39b242d09be2f3826e81cb006c149815101c9087606086b6827f087409f4563808621422a9c3bb0f5913b60fe914486370ebc86a423186361ee20f6c5530ac608c40f6886d044a088c11491491176054401280191162031c1318688846308941118229229207b4987856d117907b61188225044608a48a48151004a00640f6856310e2163443a80c704c6030476941ed87760acc1188225044608a48a48151004a00644388875018e07b2118d30f00361a640788225044608a48a4856f0aba00942b5856500321a1c27680c70462238c05d811f1e020f9421a8efc84631a1c35186990dae05d429a815103fe03541128223045245241d882310e6e078c31287b50f1e1ebc46f90c9077a43b436a8311105d08c611282210dc2237c11886dc8d0f1a8c34c80f1004a006435780c70d621b5c34388df0dc3050c44846b18452089411191491276238c29580bb1e0e148c49a46878d461b5c0b986af02a21a640ff80d501e20ec411280250442006406388df017a3b8c7638ccf06221a1a357c6a30d3207fc1128223045245240a8822104621abc35886250a6e359c49c826311e11ac635886d70dbb23c40a288908daf07fc0a880d50d6b02ec3c246b18452089411191491272051444c46af8452089411191490ade00a4357462582a203541d8822504421cdc0f187b50f1e43241de86d50e0a0cd414d87270c4a24f2357c16f02e60e8c49d46a381e208941118229229224b40a880250032031c47381ed84c607b234cd30f0d320dfc1c188e68d330894111822922924c3c2b6892c8d2b24b40b988bc8d1f054414982ba8d13088c05f8ed283db088c1c18ed3017607b443b468784da0ef2333c91f069624f218bc7b50f161ef41d880d5040e20bc18b81e28cc71c048648e8710d918ae389854486970894110834b0e4d189613188f68be3082c8da449f868a0caa1cac49f16de0e522ebc701266d163643b887506fe21b22b6c56d11620dfc471456d86fa0e2445d4569840e17c22a0c987118e23b44a48995017616321d1d12f09a509ae05d838f0b1905460a882af04d50e56441844f10e90b061c090c884d715ac2ae85cc842b1194235887c8017002c41e415180360b04538821502a209ac15d90b10dd61b9c10881c90a8203ec48a856f005215742b5856508ca242c484845f09ca047c89790a08583054413582bb122a119448589090122069a135c21504521b3438588d902a2240c8b7853f116a225448484e9121e4b9c48c42158aa629c446c8553116a0e8c2b1839510e602ec0a882bb1e1215e41108ec70b26089477182231da617cc433856b042a08a454c85a51202208c13590a905821d922b1c55d0ad6156e15b85cc8aa745bc11443a391b20544481837d071624042a5891c8693125c7c5432d8d361b3a0a8c8d902a20cb40f64333a4de1eac74741ed844a087c2ae856b069a0c0c15a83a30b9505460f688ff02a20894012822100321c541a982b310e60ccc70e88b5018e02ec7638eeb06223b8a199c2b50aba15ac1d085ca865b24640f688ff112a0e841cf891d0aa622d20f6c349044a088411889130e4e0cb4195863b0dd21bd40f381f3079207b41d0891c83db24640a8833303da240434686fd056a24542ad88950a6e07b448083ad10aa213c3fd876724ce175c1f384611215156e37f86b082a30d341bd81ed1202089410f830506060e8c48e8387116a4cbc0a843a387461ec2199c333116a186c112821f073e156a199c61b044a087c199891d0742156e1a68304872b064c10f8025003221cc06380bb1d650cce0c983330c36089410f87b1069e0c22199c9190c42243a0f6c22504460e5445a839306e207941b986e70792225411081ed0dde0ccc47f854b123a0d3c48c8553a5c6243a227c18f089d152e112822307364522298c3431aa913e632081430e961e7c421816b24de199c0949204858f016c01a84f90ed2410c2a58549058e1dd48f144f9a1521e44120854f058d133e33586710df511de7a7884b0d5e11da231c70119fa0efa227c22504461a9c1bc4427840207fc43b43dd935a0ef21ecc46b08ca26da1ebc64d0561006e3e7801b12da1b744b082b708ce21ea1eac7110cf10f4e9558478835319143cd401b8352006a1e0c6c70ba10c66388867a857319340ca42b18e1234520ecc6f10d9d06a627486e0832b1c4c274868081930eac0ba8780805703548bf933a804f1a2434385528037006c33140218886)) (q (ReplayFast.packedGroup 6 0x1f7e2578f348e771cec5fd47db87f216823ecc04d22790b5e16b83790d4e12023e8cf190cc23c5a3e7c499095e3cba3e1cea11d56125c75147b19dea197c77c47ad97de2a3c19b8ba88f5712bc25690768943129425384a120f9195608f84028ca3195432885708f53130407445bf8b7e1bea3d2c4df25711e6e0fc91af02b11e6632c86fa8f2b008c0ac47918d7a1b1437d478d8cde19dc37d47838cc24152044c1ed01120dda34bc5d10d2e15c23c0c6470cf51dd606080bf13891d9e813843520511d7e4f5838513f908e6330857504711d6e36786ef0b4203423abc4470aa217423a7c6590aa10b1e1bb86a5058d1cf60588cac8e77429c5cc46db8b0a3532317c62f1e111b460b18e488d6b08dc0048615064a1a562238570858f07b411a82c68cc71a543318ac88d2b0e2c1c48ade8d1f06fc0da81f88d171a2c1c5838915e91a2e5f9838f15951a1e56d838917b519f60ac81f8878316041e046678d7e4cf2027c04f0195198e1c78bde8c6b016c2c992028c5f19847854605814a032a301c63d0cfe160432346019d82198476145e7820603ec0fc457f93aa274c19c89de83130624286411d823a05622b7cbe7066e2e9a2b5c57d1b790d962dc83648abb062c0c3802c81c30384975454b846a17422a0cc81024914d607b8e7881cb0394154450f853e02ca270c5752149041608281f8896b15ec8af449f893e12d47cc84a91efd12d624884931f0d127e5138fa0872f1a741cb86ce88db137c8c3442f886210bc2df850c889f1bf494f442782e61a3423642d184020dfc1689150883b1c5420143a38e26139c27043958b7209fc059914a805717fc0154361806a356a18dc57b1ffd0c4e300831121b61fbc86642c78a1e15c2139c273106d0b0606e831a84db12d486c40d78756035c2eb820704d90a763af9190851f159c2ac85cc84d7004c93a42298a5645920bdc7a51fce3b1c1448fa682a331e45148381145504f62fd87e881c718d43178570818f058c2fe402b8afe010c24b80e280530b6416d8c80804b07b41bd81510452009444683a10a960e9443b887510da21c4100817300521ebc3de90e7232100a601281ed045222341d2886d0a9621d40b983a110ee08041bd8225043e1d640158029034a04a497e402b82a200940f68229111a0e8443883a510da152c43a826310ee08041bd8335077a1edc3c3828f00530094114888d03da21c41d280c110d90096114815101aa07b4012801902f60e842a583a5018e0b0409e8029116222ec05f8784805308a40f6817b0742152c1d280250032031c09e82c102a203541bd856f0aba15ac2b2802911c605cc015878f0f5e1ef486483bd0da21b543828361053a23ec188834b11bd00ae2a588e302e607b41d083a5058202f439f875902a203540f6837b0762069407c800703c6056c4484029845207b40bd83a10a960e940128019018e04f4160815101aa00ac2b7802904d60c4c3de873f058e21140b7817500f224ec498932507450c4e0f6837b21920ef43828667066e2262163c0bb02a203540f6837b07621d6439f81a5108a001c0f1815b113109ae05d822903da05ec1d0854b074a009400c80c7027a0b040a880d50f0904f6160815101aa0ec41128221044609ac34a88bd125a02ec13182c7198a3b4476281e3062604f424f89228583081c0ff88bc82f708a40f6817b040e07fc4ad839f11ad05ee11481ed02f6250422783990726269c46b817511fa02ec4ad815101aa07b41bd8395108a01e420e87bd0eb20b0220ec1ed06f6087c11083bd066a097a1cac9a711ae05d447e80bb03da0dec39d8753058306ac28c854082f708a447e81ed058205cc0bd88d7134e0e7c734868e8583054406a82c7000e05441d882250442078c09e82c1093e24aa163c15104c607b41bd878f0f5e0a6c36d91908583050c456426b83da180c47342298d5608a210ac64b0cf9044e26e87a881930f1c15d402b842a1a3c10a8151072a03540f6802b0a960e9406488c3128a24cc47581ff0d6900ae10a839503da00ac1cc811308ce2602089c151072a03244a2893311d60b043da87a722f639a44bb40c988ce0e52015c21503da0dec01588bd11ae1c0433187b7074e2084463844f119e145c8f0402b842a0e540f681510ade0894014821f004a08841118019005621a41d380c7019222b44ca813b06aa113c05d812f090e3a647518e971d363a547548267022618142c98579193500ae1ca821504d607b41bd841d06aa113c213878f0f7a198c0128019018e0e540ff821502a2035400383b1044a00a410f88e712a602ec28f81751b424cec015889b0d0e04ec3ab81431d363a5439e82c71089109e0ff81ed06f61d6439f842711ce254c05d851f2225109e0a880d503da0dec10f8221019202ec422876300f2097c45483510a8220b44d1441d874e07b2135c26b0729003e0ff8527001d09ae0f683a7089e23ac4618981128a09ac4bb4215842a0d3487f82b512d613a42f34395872a085415a8886872b109c43b841d111a08544438395040a21aa1cac3950a26472a1cac8770e0207b41bd83c30f6e20841ca442790ee107444681ed06f621b421383a7089e220c28f8b6e883b21fc43e81ed005200942b58019086245bc311886d0276220c435812f0a4610743668f8c862f098c3c691a0819307b41d3844f02a2) (ReplayFast.packedGroup 6 0x36b44ea4911962228f2052c79501491f7e3ef8ea48aa7154c5598a2b06762b3a487c0ad08652436139844311b109ce13992df1df91cee1c783890e75220e065801d1105242e4ea89df067a26ba484c5fb0b82047c43849078bba15b4350859b0cb109fe2e285f904fe21c42cd85dc920702b40fc46678cce1ae408f88bc830f061c1d3475f954202f44ea436d8ebe0e2c481411d823a0db2482d1711481240e4fe837d13dd24061c2838b17691f9615b80250fca1bbc8fa42739dfa3c2476382731c5d179e2f38a73070a2982427d0b5002e05da1f5c30507d60c32118c04b061905460a8884f14e60dfc532415d8462057247fc0c1017e272247ec70d0d9a14fa47dc1c501990ffe9a3924307fe398c2cd833090fb47ac43e48f999ba4b0415448f58bde23d247bc64b080923d607682a891e715e46ec85931b0d179e1c5837d14c906f637d811f0cb1045e00981bc822b4aac6bd8117022a179c8c147b18f623bea478c6b1221123be325863c91d71ac422d449d893a0bda2e5c5670b9521ce47588731c0a2fca46bc8d7080923b621a8f2691d748b443948e99e8a44ca473c57911cb164c6e446e388ca1b8a471c5e90551238674f84391ee1237e2dd801b07ea2352246c48d1e2121de221887691bb1a2c5a988db965e0e3455348d9a09e10e477e48d7a21a047a468cc690ef51fbe3bd80e88a7314e42e747ed856e23242e747db8fb6034224fc7ed093e12b43f7448b8e26122a035d04100d6234421d8ef091ab16ec21648cf8b7610ca45bc7090cf516fe8d588cf116d16ee2dd85be91a70edc3268446918b231405948d1a0823bb2142c0430509233e8d58e5509564252466c7090f0122864508b2a90030edc40048cb859a3e52464c08d0aa105f60be86fa918f0b8c19548c5a3e2430a40ec30d103a0c22435c03d10d50a1601d803f1d41060e0c18284918729145ab84db169d19e637786e70cf122b638488ac90e72afc57a8381159519ce33988728b9715642e548c18dde1bc42d048b7a0fe12b483d45398b021afc22385cc82271c1408940d78a72035a063c49b018d044e19e81128dc3146c37045c38dfa170a26cc20509b112de0fe84b68f57129c3d546a18d4222da1cbc70f072d08a63868228829f01d40a748bf811e022c0488025005922f62e385c5056e00942b84599846e1662010c4350041170e19d85c28bfb126c2fe44d989b24c9a25bc145096d1d061c48740810f137c0434387870e467a45dd2b110c522e67fd84391d9122d68198435207d209e77a8439207d12862c98fee893b127441342f7916a128417b48b5a0ee41e42568f80904f128c4134865888a110477e481390ca204a3f7c4950fde41d2433c867116a111477648b785aa0dca357c1ed0d5d22d6433903491230804294c7010a5106b68c681ac887b10f4798844320ed07760ee8e74850b02bc14247eda11e1fb4838849e83bb418c7e181dd20ad204e448906910251a662e3870b0d3203448d748498e1608dc004822110911f863f086fa914b229451d48ad8c8e206c35c86fa83e306140f8405f86fe017a27ac2050e0a0f140a293270c7e13d45a648ab87ce499a454cb1502d511b60fe846c914b29241c08a38914704dc09c802c8d6f1c143808b6083e307c42c681830d6d22865a2838d1545227e257849b20a10efe38283be913b04f422385810d72174244dc6510b41226690984850d4d16660048598912f157c2b3865921d522562ba863491272edc1c18aca912341a478a488f85123992446cebf05163eba445c28d050e3b6a444d02b1f760a3477a4879a49e21e2443c023016219f2115c18104552216166837091074d5420348738cda21ca440c5c70b8a17ec32387810d7204f243fd00d1e0e0a247e1419b833604ca015cefd1e163c0c0158eb290fb3f0443e8ed9050e3af243ec28b051a3eb243dc58110d921e66948ccd05123592434c02319590b0e16188691d6921de21a8f2490eb0c2c8fc82d890e7111c071480d850643d487e880c90cb111421b84411e1d19f6432867c90e30d048f5886f803a101a436d33d0c7121ae0208e948ca7194c2d047db8ca61f6a434c2c31f49219e22084431ded200e1db85fb0bf217144014863874e0b341bc48518af200d492a40c78066031a425c3a705b61a9a264c84b10a22aec1c28ad084fb09f43ca84c890bb0b8c353485186fa0e2c563484f82a228ca425c389071e0e0c5dd4849849620f2420c84117be0e145d9484187160df45e14839907229fc52c833914cd185699e8615061520f62e285c701a2200241dc6bd0b6a174241ccd6d066e0cf45d04835898e1bea40ac815074d20c63f38378904f12847d0481d859a0e9a3f2c3b50df643ac3f24421884235ca1b4c3690991206e3238678902f1c2c32786fa902b0b6c1bc4813886a3c8a404d1530cf6193412645c18b822022353c6a723c91ade22386a8830f0b8c1bc818b030e1ada408c0a5019d1e5600e8794901b1c54203464f823e10143278698901733d486f872890130dac13f4807a68a44ba402c5c50e16200e2e386bd1003194437d47f98dde0d9c19747f5868e1fce071867a856319341a382b08fe31fc47e684ad1fa11fc625584af1fc51fbe255849e8fdb127c257908e8fd327d44dc833713cd1f9e2da87e58d4215c23f0d1af0ca615c20e9c6fd03a5))) (q (q (ReplayFast.packedGroup 6 0x4c1f2490783ca151a469cf91118f10e475548a5882633d412f489d89d20dd244bce7101ee3c0a441d0f901d20aa2440c01700a2489a37cc1f70df2117a436c3f50bd6116a29ac5351e1521a685a85992549214e37f86b108bd21064e28adb08d22b4a253c4a708d6119c61d44a794461194506448f891e129c82e451d802e48ea088c51d02223f442ba8fce906b008446c48038c82050c92641418b3605023f7c70d22c91fa63718a1508ce30aa3f2d33f1e9108ae09c822a8fb710a43f046d1a68a1b4229dc713103505f629d817c8fb31fbc20947cf8376045a3e2c729219e33d23e1c4bb09091eee5ed8c23071a2b6a3cdc3c509f21ee237fc0e70dfd1e0623080e70fad076637581d88c330b7c30c473ba08a3392329c3fd0ca5184e240912f10d249b2010c443086a008223ec6bb0c2611f2378cce5195a3a0c6bd46d1a27613f441a854a8d3f14cc640887288c70e04231467b81ee3d9a331c443086a3b2a2fbcfeb1fe63ff47d98fe88bcf41ac21c8f168043008479041d78b26075a2a9c4bb0cd10dc634d85f683230dcc0c883708a3b04442be857920fd10a637887da86d310a41b4851c8a974d1489a4541a5ca499a28ad0910a2914767e58fd08a2b41cc249907e89231484291851515fd10a67f193411f99107684a907b092e42321c2cd7b08650e0e7458e7b092639fa1b6c2df04e6127a1b4c4a909223f7a163c6ef0dea1bdc3f0427f8b6e1f12139c54124b908d608f8570845b2d2459683811641072e0dc8604837f06fc0da8428836f45ac8a68f97092e3e120c3c69f0a2105463e187cf1f523c62075cefd08823c1a016c71503f21074073802c814b0e9c17286a680e341641b4401b8e2e01c408d80cb00360adc0128153016e1a4c052837b0bf2054474691cb038e12048ad82b5122e19ec32689151222097c2a582350732089c2db80eb030e02fc50289f113fe214c4f6418785221e243dd81870da21fa42eb8bd4830f29d423389b482a301c40a980a50e2e0ad41d3825f0a960b8c2dc822d0d4e05420a9c717056e00942e285c70f0222041e08482814b061c38b807102360adc00d80cb220e1a4c2fc81531d1a120498485d10b6a16e42db88d323ea244412f8841036e48ac052890c836f196c2f982eb123622720a9c153030f161412f4153819a17442db88d31222198c0a7c19702773bf421a8f008237192c91e40cb89d21062038c01b0e2e0ad412f858500e2046c2e880cb0b6a16e409d879b261104ee12f81871072054c463411b80e217e412f8585056a006c38b82b7004a17141c18838819701c42fc82b500361c5c15b80cb1072168c490813a819701c415a82c7003501c62fc825f0b0a10642728413023608348b791cb016e17442db80cb076e01c40db8715080e117c0f988c6818f19842ba80c680e30adc12f85f908321394209811b22de02dc13985850ba216d406583b7027a16dc734869309020abc43891cb06b2083415a801b0e2e1f940e5845f029e44a4038890d04fe242c452917101ee392213fc0bf06d901c60388924839707bc0f981cb05d20caa038c407029e01c4894838512162294368827f16a10e161b685e70da209fc5e5838518a509fe19e846717c109ce02688828197097c2c2811b22de17442db85b50d2610648e58359016e104c27285f9056a006c38b82b7037a1f640fb800904e2117c0658ce919da08e4663411b8826106427285f904be161415782b500360adc01282731076046c1db88031212061c17180750655046e2c2883b056e033438b85530fb20bf4171827f0d9a151448c81e503d6148c28e81bd268a431408d8c4a84ff174444b83a684e7104c20c84e50bf2097c2c282b500361c5c15b802504fe09cc2e283839002194435d92db066109ce38b801b056a097c20c84e5082609fc2fc8585055e0adc05b85d110e216d409d8c8106ee0546299930a8277097c2c285d10b6e0edc43680cd027609cc1db8005100e0542139c90b017a1d7c512833d15590546264890c8277097c2c283b710da0edc12f8233000a201c09d827310e61b440a8427f856e03342fc82af0aa61f6439d827f120e0e0c6668efd0cce219421a8273124a3c1c27d8f008707154c0a38ac507120e0c982833b1709249666689248e77051c05b86930a961cec32c8ccd088d2496334827290cf13040de46d18da21f0a3ecc9b1017e051a3cdc4eb058f490c41c40cb856e1064272841304d6101a00dc2b70196066443385b71c7a006c15a825f055e161405985d122de1b340cb825ba2462af4775401b833216dc4338e3d26421c5c15b802508321394209853d0e2a096c12f85850ba21d5c29586bb0b3619443eb801b004602b43cd40cb8e2e0adc0668e8d22de472c9848cc1016e456c0da91070ece032c12f87d9058e21045958b1f07022d12065c0cd22de02dc272841304be161402685d1019621be137886e92471a1429448a18cc622823bac9c91426147c50c41978eea065a490c20d09d6151a48fcbab066e2fc248ec4bd0b1d23de32488f6913b1c44335889c923700246498dbb1afe016c2a485930622468a48ccee71d9e3cdc11c8f38922f0bf412f40eb88be23ac07584049227289419b8a9c8463244c4d740a5819a49ec11891f507d6189c0268307019606e405242318fb208c489e491597be2a0419b8ba29227) (ReplayFast.packedGroup 6 0x12ec2608429117a00046cd850b0c621864294406386a20d1401585c5082617ec2fc82af04ae09442f9916f019a018c065809b05e20b7c6bd832d10ea10cc3a381110bce0b0c41a880f20863b5c3b588250b4a164c33185f680172cc45878b3300162c72065c5c50782120c333409b81360dc4242830b0d9a15140f5889080c700ac20c835122de03341a285c508260f9c26b85fb0bf20abc12b82b5066a142c333806301960bc416f8d7b065a2a6443a8433058605e446c8ed51645032e2098667083245bc06685c70b8a0f9c26b85f3004a01540c8837b0d7a0e6c366879107ba06f430787b90f6a06243fd87a703a6032c8c28baa83a72d2c5bd8bc722f631020c8d16f019a009430a8695065a162c2cd88df0fe9018e5f88beb16da27d413c8b9105d2018c5658537019603544e182bd02521ffc18585c9073605cc5db417d872a212a065d18524ce297204dc8e91c9200d4294402b8196106420982af04ae094415a8335068a00ac17882df09ca1a4c91a81290846044405b83e709ae17ec2f9865910e205f48e5854503224ba40fd81d30656145438283c50f721d2c04d862f1dae219204dc8a901350cae210887310c9074e03181d306d20e0c3178ed702f60cac7b3417d816e21c434986590252108c26b851311f60db4210817d0d6e026c10291c11151026e5248a47135e290c310809a8843142c3cd84f9027a1a7c1c5892286db23ec05b86930cb204a421183e709ae018c0be8a3b13aa080c0e9417d8d2648d42fc8ed710f205f4734872111b505f66bd817d1069074e5878a3b166e170c59c406397d62fc44fa8279028a499c10187f680571a4c21183450832104c157825704a20ad427280b710e21a4c32c83e709ae17ec19a81110056472c2a280cd03f607ac84b813d0d0a018c1bd82db074e212c1aa8481093e21fc47f81d307ba1edc3c3829102f2410c78c8ee508423c420e9cbf117e627d45f681d31595018e066833506160af41b682e909f21a7c34588ff12423aca015c0b710e21a4c32c83e709ae17ec2fc85f3066a144c29e802b016a033493d826b039204cc0318159061604f430282bd0d0a00bc29482e90f361a7c49384f98f36314c50c8a93175a1c1427c87b909951e6e102820713711a7e35b8b5116261e6c52045298222225a174cbf117d62e4413c88e524cd00ae29e80b70d26196401582e91cd247e446d83338002110c09942e9909614ca015c53d016e1a4c32c85fb0bf217cc19a830b01a20af4242853321c600a401182e9135a00ac221800102fa179c3fa8593117100ae289813302a204f434f86850a5200aa174c11105d22fc45f98b9104f22b2c1998bb6924f0e2c29448e5a2ba49ba285c00102f2110c00841cb819a012c0e5442f885e142a11ac447046914560888369070600d428a90428feb044416185e7050a3722031d34500c61fd42a946958c2a196434a40ef814603ba46dc5fb0bf204f48858756914b27644e089d313c2277c97189ae912f23a40db88e51e9922469a281bc911b26b4515488b94b629a243bc5990499145e28b89cc907b409c2218eea831314340c4850901620fdc21847f589fa06f235ac647063119c6830905b09363dd228ac76b104a152420ec5150839179e43b85e681071ccc00680828cd7094c20c40a18b620284338866b088d19ee1db87f486970d2c35a40e181c209aa2b7c67b0add127626b849c85af121416b44d9867a1362329c5eb0ca511f62da847c82371c4c08d45bd8e024cd2153c5bd054d1ba601282b7131913d619e84f4852b0cec14a464f8dd2193a27cc33b09f11fd6385883c8d6b19343fa4225844a1ad216bc12305ad0e5e8cd83971a9921fe5a98aa7169a2cbc345851f11211f667a688e91ece3922345c68b11b519ee19e8b8e8c5f222c446887e89130df455f432b912e124c29a42f59d4e3ce424d8f2a85d323a40a88e490cf63d32167ce591cb505fe3178eea80c7073c0bf81850911015e02b82e919160b3c02b82e919160bd402b806305d2322c1fd903085eb011c20c42e980ae095414785cf0e1a139498787d905d218dc17a832b0cb224ac223432b8b0a4c3c19582ba8fb3139412a88a50b9e0cb402b916f1af61f5c08b8c8b0fb2249c203892d84ba104a493c77b05751f6681880470fb122962e7805722de0d14818804712491f6645287d904bd1e0e3c19052920f02f44ec48758b722a648cd40d1a3fa21d202bc0d104ae173c386805701a20d1414789270b06337485a8881120e28c2493c05707f6034202bc0d1068a095414785cf0e1a139432c80570b06382485a85cd11020ed42234057851e034412a84e50b9e0cb4240834d0576095c12e82510222104c8b780cd11a2101c02b87e911d2392430b815091a3234447a48538d861aec433855081a30c3470480d1061a0b3e12c841881a30c34704830d04b2441c18682330b0a17342db8255004a173c0688cdd25820c1c147870d09ca104c49386f910a60b3c0de492b87720aea493c883057523e648187950fad0cae122832b03e623e2492c25f048a0aea196c70d0a560cb2490c1791df9246e77681791d610a9e1539058920709fc48187d69117222c43f4919848a490a270c66109c10b1e37482c6922f19847e249158b0610623f3c7e706ed0e0e1c18e7c921b38c471a84971c751b5e32886d69213)) (q (ReplayFast.packedGroup 6 0x3fb481280fb1f6a15e40d3821b9ece39b20d3c10108863ba208ac0fb022a04c412e8308826303ec7da8f5b012e3fb481285791b2639b402d92610452405a08ac131022a408420483e08263102c98a411581e2025c7f690250b2603ec7da85791b2639b401a805b01021cd441485a70436196c0d39016820b47b48034097a04a045414f9007052603ec7da857904a639b4128901705560ab412281311dd2025c1448d3d0ed21dac3be882504ee15342d3865b020904c608a82531cda094480b82ad02623d6c07d8099060904c60b18131032603320b4c2510611045608a83951dd2409407d8fb51bb21dbc3998251202e0c141f383d501e2476480e83df204205a404243d587aa0aea1f3d02501f63ed46ec876b104a0e5477485790be61e8c81080f723b240741efc443033a1ca4204901a87ab0e8415a85ce872b03ec1ca825106090e9632688b6826303ec7da803f0af23764098808381061dba1cac25101f60264184411584a639b204cc1c31b26045204bc099012e407c2879006860f096412b83948547095c14dc259049e040e704801a81f70a6c77483a505363ba412b82a3060e03ec0268725203e10ec47d902281f70a6c774825705460c1c08180fb074a364c220809d20450a8e14d8ee905460e968e3901a85470a6c7748159204601341d285cf056e1c9415143a585363ba40ac9023009a0e9488182a38876407a0acc15922b50a6e70484432035041607b857e81fb03f40824177919e008c0bb4247848e0aea13ac2a304bd087e10f82bb049e238a0d5c3e903f1064659d89d708d22d02079c1db01e606aa06dc0db0e59042e22b83de81c7142c283409d838a1f5203eca25154601f40c883d50b121c641d9933d06b2441203ecaa31542146c28a8aa90322186c1aa8aad04ea2704274807d0ad2132c555870120961b1c557407d8a2a2aa40c8861b15420d5455684e90ae201f428d8205028a1ee43a587fb22e612e403c83e7082d01f628d80e31536145455481910c360d5455682751382035410283b1028a14dc45988af0da61b7c321864509961ee43de87b50e96078c3c5882f053602742a18205028a39348b9810b00f601f438f91e28a37145455481910c360d545568335122619340ca8aa286ab081426e863f067a298a13dc713269a0edc968910922ca1f4c27f872911ae168c1b38726832314545548191155a2a9c0718a9b09b22a8415a8aab0bb2146a13ad2d1154506461a88aa302bb13a433f40e38a2a2aa41558aa101c6136455340e3955a0d445518aad09d2162c15689c105562a8410285151552051445881950cfe122c31d8649153a14bc31980e302ba2a9c557807909b61c040b6858d23161d2413d837b0f3a48040c8415d955a2a841498145116218cc0718aa70b5a136c8248e6f00f616341aa827b201209d43bf90ab104a394c0ae85488b1b2abc5508a9f074e0e04815458b95460aac5508335067a244c15c8aac8ae31454554854389b62a9a28ac51515561c5c55184e5241227041ea85070ae114561ea8aa31586141e27283f30a861bcc23043d587aa2a8a0c3c1870a650f563758a2507aa2a9c28389c12412139428a8aa88a0f141c2b8c46715490f5637a88b1155a15c427485e10bc6038c1ea457195562ab496889c10a0e11a455245078a1628942f28aab1552141c2b88aac8a2b136428a45718baa2a9c26c851a8a0f17942f785068a170fcc285451b8c7e14dc3818aa1220a144c553930f06f63a4c1c98aaf153e188434691ad222d14561598aa08a171bac37a84e5137d141e96885890575130e142886a875b1d0c743429d875a035414e44bf8a5a482a246c45b08c207cc4814395849e006a03ac4c300e9049e0f7812686e3194c34c42df9d12018471b42cf981a2ff42348a0081b7036c1ca8f1885071b2c167828d111d0746040912b149d071e1a881a7891a08a417882df069a28b414181c7237a1a0c6458117056e095414781a70f821bc419684032276104c1b88abd1069071e10481d1026e04e40e3448d84520d1402582b70b9e023410887ef0f8245bc40887ed098a0f72210c51b13d22bba114d1bd0f82095c21091bd097e09440468351068a0adc07887ef0452069c1ee812509ca45d4088848c897f46f425f87c089f32f541c48ad4897f46f4046842105b60d441a28257056e03c43f782290e1a471c0928cc10c2a0444884885308260944246c7d906e1100e20184e5080d120e22784758db24ae2214c7c12379108621082570616056636691bc80eb01d40ac44218fde46f2202d2bb16690fa625f83e884d309a459c43fb8b0a4b021fcd1550b4d071e0e386af03750f7614782550e9d0e56177848c8707047c2024371a1c23032154cf61207a126c81c40b181620aa42c6436d88ea437a195d2a922d21ac2174c1ed0fcd0b9e2c28cdc8553141c219423585ce20c20c8d0bd0321074e39482a911ea4be20c8c6a10ae106262c18cdc824f07cc09386fe8057097401540cb8b8e171444d867a80c7184c39d402b805600941a6834506a2018c06585810d7e1ae431882bb07f624b41dc85e910ce08d2065c06300560d441a680570d8a1af41cd86cd05e2151429f81eb09ca0944496911f023e101c00f87e9093e0a3c897409b8fe23d02031c5cf005700ac2e38413083217e412b82510be6009403183f90d32) (ReplayFast.packedGroup 6 0xa82055c2b701550a0637b864e80a7014c440422b923a201a114c46b08ce300a111c6c90d8e3dda04ec8e9013a0da2104c1fd03fe08044d941af85ea06bc04984951e5d06be24984ad1d45060e7848ec71c5e3acc22b8bcc81571f1c15680aa81fb08442098107015f4bac20140ab8b7202ac82c86db23da060c1ea8a570b720a046bd919b04ba06ba055c7ef23da16e482c83d501560a043668875015e295c1db809101fa09740ab8327116e13aa055c5b9249e0a040558211045102ae92785b90502232426282110155060e2dc82230412173c92782ad23da060c140919b20b243940fc8015003a0e748f491210fda0b34262822a80e316e4927807087ab160466e4395a50e441a187c70d09ca1e6211fc23f0b9d0b2e43c80110516348a136cec11f620a2c80742218b061d720d3cb4714822cbc5848b5109ea2d2a04bc55f0aaa173437c85eb012e116c2fd85650aaa157c12e86b50cce174206cd1df0619025e2f5910908be1dec0f48097223a1b0204bc5eb08b60ff443684ea812703647c38093012e161421a85cd0b6e3e4204bc0d91f0e09b404b80d91f0e024c22085cf25f63e8204bce57012e3e8a06cc09301b204c47c840d9a38e231a04bc25704a2025c7a4409381b23aac0498e571f46069c04b8f4904ae0e520d3c0d91d560abc7d185fb0bf2093c1288f490af2069c7c4859f19ea49fc0ac8fa1061208942c184411f0d069e7d180931cae036475585f31bba208c8578b87089611341f440d981b23d247d180931cae00c415b85f301ee069c7a8805b0b2602043978735215220a4120854904ae0ad4187865b13623db20d3c3ef01b33e8c0498e570be6025c07b88511f12167c110409381b2470c7c383db034e3e24165806d056e024a0d3c2591e923e1c0218fa30af217cc0d38ddc84db09b422184351d5601147c8426d82020b2a11fd16f0199088668e84431f0e088405a88d28443160c11085b7026217442fc869907a9036606c8f87081e102c7ce8f8908ba208c85790a904ba094c7b68f5121b209b426a84b3047e3e6222ecfa301b23e1c2058f890b2209647a4840f1f3a15e42d3866504ba3db206cc25301b20b2e2218eaa81b33e8c7a8808f04b23d241ed809100563db402187251f2203647ce86651a1903667a882591e923e8c2bc840d1f12036469b423f890a01961888064808b0114392423b8af200d402d92bf059633c204bc0351ea2164c2bc822700b608ec75580f70c6a4afc04085f3051a1cbc854823f0526025a11dcf510476471c7c3423b80b6164c22b823f0526110c755857908823e848f681591eae3dec143823b257e0b2e3b5846b0595115e02d8579006a1de48548733104602042358d5087df093c7a443e9a48e3e421f3c0931a96019c034868e86e30adc012837087c315d42a485a51bba198425043df81ee22521eac70b056e00940748077114e179440082af25d90f2686f82252485074e39488f52632074a1d7c71110110e5e37681eb25ee15121cad1c7003500860108178854f116c153845c86c30a7c12f431584be10ac00d420f8e1e083a16ec783204d09f60b285fc841f083c1e4422b84564aca08ec1ed04fa08a42ae811d05b904c62db813084cf099c3b24277875e0eac587424583fa4b520cfc03709e244ac0cf42298f2a02aa0fdc66f09d5061e36383c10d2602dc2d980db06b1046e1868305009607140ea40db8b020414267401f8e2e0adc01280db003e171c36385c51035007e06d818722ea1c5c2a381eb26120adc29984fd06a2122c18a811b055e201c00f851d25da006a0ebca0108ce2ff20c3c7172612151c0f2818706a219fa0c3c0b70d260adc01285810292061a06dc9290e2e151c0f582b7004a036c2e385c50d7617e43f040dba2ea1c5c984853321fe1c5c98488a10d260adc0cb80cd1252151c0f381e503f6144c21192af01b6309453f8c0f17ba2b742de812f0359036e15b81970a26036c27d81d681b70abc06d41d78bce197c4768f1881b74abc45090cf09a2036c41c86ef18222f5453b87b10a221dcc12b80b30cbe212c807419da61214ca08ac78119c904162da869681f712bc25a4099833a1ca2042c50502c61f3404240978af201e404b85351ecd025e11b857900f2025c0788f66812f0aec1e3825e80cb03ec7da80971fda40942bc8065022a39b401a805b01323ba407b873108864afc31a872f20360a2414685f32152401c80c8bcd1bda160c1498397057502661148f5b01f63ed481280971fda164c08a8e6d0af2026480c81d70be616948ee882905261dc474882870209075e81281151cda08a47ad80fb1f6a025c7f6803501324064025805b00ca15e4122829303ae0a1c89e9006848b045407d809700ca0aec1a6825e845303ec7da9025012e3fb408a8e6d0437016c2bc92610b2637646c583610ed21dac0b290a9104a478c2d2926f0c8217d441f411581f63ed408a80430076406c8e38ee8822b0454774804500ca1c9480f91c7086a406a0d3d221105104c62c185cc822b097480b80971fda40942c980fb1f6a356c332902108860fc480d4065812e3fb4812859301f63ed42bc8115203a0194098822f0ed21dac857882507de11942d24131826203ec7da803b02023ba2098d025012e3fb407880fb1f6a15e410d4115834e406c08a804900a204c20d3c0f1012e)))) (q (q (q (ReplayFast.packedGroup 6 0x4218411d800204721dcc001110d0dc60008370876f00041f341878002061a06dc00101b505de0008176876b000442743b3800212321c1c00107050e5e00083dc86b700044484357800221ea19cc0011009028600080a086670004481431b800223e218cc0010a950c4e00087ce861700042a9430180021b420ddc001037508ae000822a85fb00043ed42fb800219a20dfc001037d00b6000802c837b00040de42eb8002201a090c00102410b8e00085ba8597000446a42c9800214e2162c0010f210a9e00087e0853f0004456428b800219ca13cc0010cf909c6000861484d3000440842678002205a132c0010ca9090e000878c80df0004037423b80021d5a070c00101c1047e000811e827b000409e42398002111a11ac0010b1d08c60008550844700043134217800246ba104c001268907e600086a283ef000437d41f5800207e20f5ca01167a02ec56a41ab800206aa0e3c0010362228c0dc8714833f24045e2837d17d1016e255805a80bf132403e805f04d1066e0fe92648313000431e80db0631043e25184a50125043605580cc821333d486780e881f708d41d3409f82120c2a040d1f101660a9a02dc4a90125003602d800d1c8e470c7b78081072203ea040c00d1c8e470c040405b801a391c7d5800d1c8e096479f8f6f013e010c7ae805b01033dbc2218e9e801b003474f91c7001a3a7c7bc8f6f079615dc040825704a23cfc7a582170b2608ec220843508ae3ddc7b88bcd0b6e0a4c1e0894b23da024c7b98f550ac617fc13340819eba3dbc01b800d1d3e016e7bc8441086a3ddc7b885b70782252c0498f730cc217fc24b885e801b003479f8f79049e3d2c02d82571eba00c407b80810e5e1cd4854882916e21384188809305d63d62006c10d1ef215e405a80f7021e024c0c48f5505120034470884d0ed604c47a588250be609442a486611eb906260878093021a00c405a88e1031202cc2f9829f07d104ce1e48cf4821f043405a844511c2088c110410d88863dba07ec001038d027e0158f6f013e03ee21a8f70813f0adc2e7844308823a7c7bb852b1981020e47f890700f901c6038927114ba0ce413c4071923e2a42004c35b1c990006000800922e901962ff810f0b5e027a02cc57d010500462b7888b151100362bc82891a79002600081f70dda07ac2a38409081e471c1f28015079e002463e8439193d002637681eb0a8e00042078e09238e43d491b85f303ee10241f28015079e322c84b8009001a15e465e84391a65003667484391bed0026004805b001a350430b8ce8801b00242c985a50c6a208c07b90af19aa34dc66c40038412270c446400180b20004658825908ba04cc1cb8ce88003003412e80fb002200340328059000600046438c8303ea07ac1dc807105e6323465a8289260503ee00682f100050046006806500b204cc1cb825d18f90036032800d021a02d4990800d8002019422180090b260004138819b002204cc021822f072e1da46768cc721520c44006406580b2000c000825904ae324417d8c8300120bf41718cb5191e12bc189405980b20c1c0328079246e02d487a406580060164183923704ae0004138806519d236446d2839705fa346471081630635019607882570012016c01b83f901021cbc39a90a90f962dc400482fd05f603ec0328da681f703ec3308cfa80b3000c004845d04e2066c099839719d233b4663823905e2332a001c003249e0164004845d002204cc1cb8ce9199a330c143823a80b3493c02c8003000203f4221810d82660e5c66540fd8002097407e8397088631f207ec0030665016607e8003066a03c400080592456110c0cd4059821a000c19a83b707660c140cd8059028d0436001833521d20edc1d9827100b2051c1da83b70dee48ac30682d9032a147207ec00301fa016408683b7076608c2086c335001208dc1db83b304be024448840fd866a066c138830480b302d422582ca8007000400483b5076e0ecc927825904ae0c1c91b80f100b2000c6588c93192232342bb8593051609c463e8c8f072e0c441ab8c83170a2954086833d058a0b242d340038002096412b8307246e03c402c924f0796002410c803700b6000c6d28d631b2a36cc1458265010209c4665872f1afa0e5c20a871a800700049278257060e48dc07883010012096402c858503da07dc1db83b30486067c41c800304aa17342e7828f0b6e23c48b780fc848736ec6bc828b04e233a41cb82428603002432d922b06020bac1fc82431b490fe602d80370aee164c1fc424380120ed41db8dbb048635e202cd24f0b0a00241da83b7076611a402c8dbb1af236940a3922b06020bac121cd191b22058c188824280b3002402d8037079608641db83b30aee164c02c80810e5e1cd42e6828f105216b42db85a70eca196c30f81471b4e36741ac843b1b4511a600483b5076e0ecc6498c91191a051c91582eb191e0c441ab8b0c88bb110c000419b83360e5c099444b844e0a3443c44318b02180c34484ce879f04c44308cac847b12bc2bd823c813f0f3c04f87608817227c8a143fd840211421f7c2f70f561274255909283a301740e843e99d3e3de41ef8f4a87ab1dd44e8851914410e763149157106d09068b792c6801b17b40068240815b02b437f8430810700fc2b58083247d072e1cb81ca864f0f6c26142f58b72) (ReplayFast.packedGroup 6 0x447412e820d023e09640478011085a40c2008c0590212447410984290116023c13e841104ba08340f481e50bf21c5c825811f04b240c434980b7019a00942c08149047633e417487e3052e017c203883d248626c42338010821310a410d81090b9e10b433f83d884fb3eac02c421b84ba016208fc0591f5601a436690ff0b9e447410683a7015a07a43f185f90e2e02dc20888330a66140426390e280d3412c0844059922a105c20c811f20961c5c2fc8c8b0476166c02c88bd0d9a38241384059882e245420c811f209644740f485f90e2e08ec15782210fc603a40818417085243fc48a8419023e412c88e81e90bf21c5c11d82af04421f8c0748cf90b361bbc10680cd03ca322c2f98257102a425c174805f001a09f414b8407083e131c20a8431013e0af410d80690cbe016210dcff71cf23f1c10d906484fb242420c406980d2016673b80591f8901a603485751cb609f47df4431a0c23fd482f8f0507be39ca08fd037085243fc15d8431023e37b4084c1090a7d10c62e7842d8e1a1b1c29f411f885204c43bd802500ae1c4c29d83a30cf2047c2dc888282131c342e740e981d2131c08443d98b9e10c4366805687ab18bc14180f70eea0f54292851687831cac242809e829b0f645438467137901660b28058821b053474e810d238e3d7a0a6c14d091239120a6cf6b01ee01e40868f5f029a0f0479e825f091e21447b0848d0b3e160c2db842d0892194467a448f821a3d7c2f98131091b10e47b143c1821a38247af410d87823d4c2218e9d07b612246cf801b086a110408685cf1ec6392c7b443c188863a742468f3d07820a1c7ae815908823da21e0c48d08863a7479e83db086a11047b18f690b6e252c1e084790c2112362218e9d009a10d47b18585088d12267d58f5f086a110c7b183911d3911ee2fd830e88d317ec1ad41ad8a4e06b4743403d807a00dc0218e2688bb22f405644498b0604c4082813c885b0abc09843ef8aea44b210fc58505ce087a1f4c25d01f905de281817687931b742e285c70ac20f2446643138c8e08c20d0c3a1099901a632f803f0ad6356c3b6854f103e0682033c06700d20c4a1dcd34d048621dc12f41038206097a1d9c6ef0c960e0a1c2c0351ca1088e184839904450c8601f856b0ede1d143b487eb084a077c28f90d2837b13040de42f784be0abc43b42d3856e0094344429d8fa60fa2003c0070539078e00387388383001c8d6419d800e078a059c0070dc9016e24e82f707de016c7cd40ad816602b482540b38b6e0c8420680ad016504d63e881790c0102ce46287172692117421640ad864216dc15b80251c7a04d4059840d118a067415a808f074e218c29e837905a622fc05684e5077106762fc8321016610340e08e69076502ce05981c1223902ce2db82b708ae0884015867f026a0c8402285d10b0a14cc27d90ff055e02cc05288bb08ee01c4041891a826b0c842db85f90dce13fc09a890f08c210340ce4291852205e42244321856e088401585b70ba202dc34984570826106400d8077075e0e1471e8321027a13fc88583990a650c8600d84c10f52196422a83210a7a07d21d7c2af075d0e1615b82210b6e104c01585f90d26174415a85fb0832161422b8385239613941d38309103a0d9c0de43858442104c34982b5083248d48e585b7074e484c1c2445da20a39a429f84e511320e9a1adc5f906b50ece1d98ce486b7171c15b80250b6e0b1432386bd054e0ce436682af08ba0d6c67a84690a1a07948ce44698b6e0adc2198015003a42d41c1802b00361034825445d858a1b342db845d0c1e1cec23081ef218a243a22ec2b7004a16dc2e386bd0d9a0a9c9a4806288af160423d43c98d720f22226c6090279112e388866d047219d42c082b7004a18b4344829e888f16dc2ad8724887700940c344318d8e173a194c209063244ec25e84fd03ed0856273871304290c86194832100351056006848f0ce10fe6328813c87d347c415d42b9889a0f7207fc2af049903ce0798b73066a29441f480ff16da0cdc15c8b6681ff16241f440f381e62db41f4858916e503e630d83a281e72dcc01989e301e6038c21d40f38066278c528820307f20ef43de873f0eb21ed41d58a5116f6051429b83e909d21c4c01989e304060dd42a380ff156207a428980f30e6e05d45be852b08d6119c05e8b7f16f203e43f18079044210621fcc3f916110fa61f48415088e00cc4f1820717021c1421883e916e60f143dc88430ff61d2c52885f316f2038c5bd84dd06aa499c99591730aea42cc5c344478066119c4f1443b88ce2de2218c3e91702294419e841487d30fa401982ba87d32dfc5c0870307d1105615a8b6c87f30e2c1c48b8322de2ac21f4c7190066278c1a68d55261e2ac41d08393161207fc5c18b6b017645f2019c2ad00650f9e1dd8b23071212220b6c337173500ce01992d116e500ce1fc8b7314a20fa45c0833d056e2dfc383820501e211941e283e70f7213740a2874b0ff639340b6926700660f721fccb73170229441f4833d056e2dfc3838205078a1ee4421932b08ca0f9a165c1f70d360b2a1f4c2b3055a2db21f3c3e701c60ab45bc43e7855a2dea1eecb8700ba363a1e7c4e524110f2e01282bb0bd235da100c07d040207fc4ea4097812e3564348430f8d920d5a000c001061d0276000809c8793)) (q (ReplayFast.packedGroup 6 0x17e408a4101a20e082c0c285f10096073a070c0f50225030e291812f1c6e38941948c8b1219029e293920d071a46da051c55f10dd012e1d481c5239603840e281b9220a1514375804b0146029c6bb404ba38e030c02581b9038607b40d8813703f2071c8d440e182020be407e40c38cee07140dc85448097071402580c32396071488282128097070c0f681b10096174c07088a2842707140dc804b039644f40f982130a8900e601c8ebf1e721094795426f857e3c72136c69d0e1627ec13689b30d9e01044fa85c70b8a1a743858025068a27941578a99057a0b5493782d30f420a9c29587fd13ee06a44fc426d9366137c4fa426989260c82120c6490d0102c617180b082130c9c084423d8e0e09f2021c043070907660ec875a800313a400042338022007a024c04905bd08c63778280845b00c41ef419f833e08b2087c10f0fbd084611883a6841317ec2fc8209090e0844175423186ce0c2206dc5b10846181c22640a181420adc0128581016e174406d83cc842313f4107c4bd0279074e6ac87290035073605589df0182273a0b4c49108422bd20b0c37b261d054e274801080a70d14029414b91ce3b1a0a0c5f9027a168408240e989ca0042027c2b70b0620ec09e85fb0bf20ad4157804f067221a2027c2530b3a093c2c1883b19f2013c6458417216a004c12683b9064a0c3c0b4404f8d26160c2e8824f01ca20ec08f8cf501d201dc9a6832504de117c02781ef03d2218c45181cd06b205a208dc3c71095011e8de80470fdd046637e8621084d00fe2928386807b1bbc172832e807700f44078e5d00623ad201cc039007e00ec75340399d7e00e47a341178b0e18341694109850a3ad401c8f40820f30445ea8ad50ec6302a072c5b70ba211a42e640dfa01e09b4143828d1db9033e10681f4816b198492b405980b22c8a044c25d082d01e68de8c8b00550016020916f008e033400286cd0d861b1c03c8c8b0112054c2cb88b7269619fc1948117220e0ecc196853d122247dc14e831b043609041c480b48113441c41c4079811201e2055c0bd017e01f203cc041000a1b340f68079079220e203cc041000a1b0c3638079269620e203cc04722de033400286cd0d8e01e432d917525f60aec149828f22de1aac12782e7043e074c0f79123032e2af4006814b25a63bf203cc6cd0d8e0e5c1fd830c80af058c1f740058d9a07b435d80050b8e17141fc4005808e022402b89250b0a093c173823325820aec00280e480af011c36686c700f2015c12c80d900ce0c32044c6cd220d01e636383a4808f1b1c36180af00821b34107808d008e0224119807910724d2c15b85cd0b6e45d48b780ab042244241e080cf08b207bc8d28abd23ee02d641a90e080f3023411880af0f820adc03c833e808f023415682310d761b0c8b786cd0d8e0c341829031022e011c084832510ed02262c28557011a08c415b828f0d7602bc3e086cd041e02ac02086c7042202d41d283eb023602248f38106816b13ac32b8838815f004404886cd0d861b1c1e78211015e15542c185850826046c40640af8d860f3c048916f0d9a07b4363855b0abe159c2db88f1015e104c6458e09061902be10880af1019010608c86c7008219fc8b780b501be065c06687b108e5037e02087c0816b0044020d16f02821b1c05a81611df63be406f81190d9a1aac77680411de617fc24b823d04b713a402b423d8aea02441ce8e2c8083058405a8eed01be046436686c30d8e010402b84e5053501067758efb0b2e4d2c1948485021a3b84020823c82c31b3436380cd01be024497591c7023209541968cc108260234884840281bf45d405a8119051e1b34363832d220e037c134819924e6121c1e940df8d9a441c363832d0b6e43c471e8c6904b502d608c828f0d9a1b0c36380b505724d2c8b782c701560b248ba832d0a7a05842db80df1c7a10cc1998459224635ec09042c989ca0ae616484e905710b2605a81190d9a1b1c8b7829b058f015c0cb429b8232095427580910a7a203420981419916382497d4119a2de0b242e285c70d9a07b435d813d058e194436383c905360c341828c8b028204648fd8412859317142e386cd03da1aec09e82c70bf21b1c15b86c322ea0b248b780cd032e3bec7758eed1de6125c8b7910709f22cf2164c20905f649a431142b9a2ea1b34883916f0d8e0cb410a87090cfe165c1d2853d05f60c6c134847925d20662134cb3d15aa2f541c48766819f033c3ca826880f3173c32682c90749011603c8045206501e638e804d1cde012400890ac808b0f6c03c804d1cde22d422180451de901e60268e6f02023bd4877804d1cde1c7404883e2809b412400882f71dea03dc0188079009a3fc41278fbb063e40242878361015640fc4eb82b9111240ec1b2880a863f3bd407b8443051240cc41385a913ad0bde03c804d1fe21c74127831f231e40cc45a84410b6e111c66090470ba2173400984ff0e1617e442482f6863f471c20c404d809a0c7c20d871d213222d218fc04d0836209a026c23700f2097c81f871d009a3bd42218e09206501360268446852f31240ba874084fb1c143808c60839b228c0e6421b97a6119c4f84131826240dc22d412382464a8a109c6eb1aed0486186809f02420c7c16c411f881245d2084c0fd04bd01661f38892802309f4335810900b2) (ReplayFast.packedGroup 6 0x28dc51f82c11469030e03482b504ee135c2fc85fb04ba0cd458a812f018603d40f1411b8236277a08cc0ab039a046c3af400b8072095c03485f90bf6322c15a8583011245d42e282b7004a094417e83e5002e00540088409019609c40a0863b09ae080403e82eb055e097419a80530c361b1c2a2934903ca10bc0d385230016298c89c81dc8073046435e80690bf60d6c36685f90b06171415b802504a245d417e83e5002e0bac284818b0672022401c807d02960bcc06682af056a0e6c00884d708121a440d38523035e002c05581cd023726bc26c89da823345d4044858300d20ad41a8834519f220ec05b8693027a205432c81e5251d00e603482af007247ac00a83e4807302240c6811b0a6601a4044818d023608840a582f300720adc066825704ba068408c8e36831b052c04482f30072097403482b7019a095c84b82510bf617cc1ad86cd034238e471488e71c4d052e0dc917480730f9412e8069056e02240668257212e45d42c182510bf217ec01285f3002e03940a586ab0b8a0bf436682eb034206bc0c184370071060e7658f2511ce3ae20a5c0690b0620ec09e80e5002e0adc04480cd04ae046c05b869306a20d1416d84870a66046432c81a107a212cc0d78ee71e6e3ce45dc8ebe81933acc0a58f08811345d48b780c900d202dc2c182b7004a04142fd85f904761a4c0c1808909ca090c1a28658830701a4204818c8193472c034408d9e663af44738ecc80d302342c085cf00d20cb48b781830b0600ac1a6835104a20aec46887e9094e05340c892c725ce086a034c08d0b9e1b342c1802b030601a406485ef22de0334178819710820b3c2918ea7025e0532034c08d0b9e1b3403481830b02160c015834d058a19bc17884eb098212f414e849f059d060e046858107d102360c181cf011a173a0e7c3e90305071e12d80108307173c8b78cdd04aa0a3c0e3825d04ae09440e7802b069a0aec1e5829303de060c1748abc839f071c0f68255020a4b0414785cf22ea00441a28000838f173c1478cdd0e1a1b343f791050a8a07a41e54183819a065c0c141c3854e13aa083c1eb020d06e6645802a8363160c2e841a980da0e0a0d0c439088a40441448fd68337171c2e28312832b21741d3418b8b8e171432382c482d308142a0845082af285c4dc833d13e9019e03391de82ab155c2b385b711d500ae043802a824f164c2c89002815f221402f4087856e173c04380af0fdd021e048808701f904664f4816882030ddc46082e8810f021c046c6c70fdd021e2c082b705e607b498b85cb051618e2026cb41010e01345ab8a45169e023459a835109b60654274864d245e011204ac08725a22d02046c0870b122d02043cb5d148a2d3c0268b5709b22cd431f808d025e136c0fe8145010e12dc0b584710e9a2d6c42387a5269e2d7a043ca45169e01345ab84d9166a023429181fd03260cd4043910713ba0dec1d0839301562d7c08c8b24810f291419e8086811b01f40468b5d012a4cbc59a4095969e01f4080916f16be02345ae8335148a0cdc58b8073164a0e04380820507861ef43d9804d16ae1c4c04a8e8d16b501ce1cc85a3059a4b2412580730d4a0d2a080ca45040a01f40268b57028a049c5af870102020f143db8821169e230c29080090252055c592839902aa4ce45ad41578d1a118a093d16f00f9040630d8a45040a02345ae807d009a2d5c0a28701078a1ee43de87fb0f6604045a788c30a2614b40048b5b0252126c27b81a9164a2c5c1a385aa820302345ae807d01f30834315408d809a2d5c522808d00fa03e438c83351aa903e603e80f90a5a0e7c08040f980fa45bc5af8b5b01f218845a740f980fa1c642988b1722de2d7c37e804d16ae291426e91ff108e1ff40d48b4e811b2cd426c8b4e809b0134522408785662cd2026c08d1682013432583530329013604680871682139438c83cf13ba2d3c8b78b5f16ba01342988b16809b188426f86fd040603e419d834d009903e619d8802811b2cd4102808722de2d7c5a7808d07022c9407c8b5d067a137c3108a630c824a5c58b40f9810e0834273930c811b021c8b78b5f0e0208141e187b90f6e210c410808d024e055c5ae8713097e2d6c07c86b282af0cf422784df08e9049e046808722de2d7c380820507861edc41087b91086135c2738b5d067a120a046c08722de14845af408780fa021c5af808d166a101474387bd0eb22d3c4168b5d0e262d041e789dd0a4a01f40559298811b021c5af807d02ae441c1bd8393164a05cc0938b17011a1ebc3ac84ed169d049e03e8157220e0e4c5928173010e2d7c346837b03fa049c5ae8215169e0acc30d82ff025e13b496189dd10b604343a883110daa0aac3c5882f1615049e0438b5f024e01f20abc08716be01f41a1834f162e2d74093d2e3169d023609390de810f021c31983a2810f2d3c5ae807d025e137c0438b170676066c3a587b907fa4c4459a40878e1a2d740d8807d02ae068459a80870a3202345ad40879572021a0abc69d24fa49e42b681f703160a92046c15700fa1c340d8869b119607dc59285d5011a27741a2891906622c2c11b882f0f1e1d64291807d02e602ac88d419b8676066a0d8c07d0cae192c58b8b5d02860cec9888b3507fa1ee43a5846d169d049e15e82cd1d1e2c9202ac055024d061606688128227))) (q (q (ReplayFast.packedGroup 6 0x129c0a6846508d60cf44f94007805a2bc4026800706a22a3c0078bef181a13a40ae848b0962186c3d68c51008a1c0401381650439003e00385891819001e547802d15e20134019838f189e00a450a80bb000e2fbc19e8027001e06b2013c029142a2fbc2eb87bd0e7e00b457881ff108a076c015400f951e00b4578812b025a01340198007001e00a450a8bef0bae1ee4421879f0ff61efc627833d0dfa262c4c7807b02ca056c60680271886038c2728c2b008a035c1a2817117521c8c3cb8294801f00a450a8bef0bae1ef43ac802d001e2bc2003c033151e00b4578804d071e00a450a80bb03fe4c3c1c982ab179203cc0b9868d2342035400387af0eb21cfc0d2815b108900ce6288c4f151e00cc9888bee80673144386804d0e0a00e429f804d0e0a00b457883890052285486487bd067a0eac0ff84d7181a1394621814501c206740ba8032807300b45788029142a144c2958296805b45bc628802d00522a3c606889d189e00e46218bef067a00a43808a15040e262c4c784cb0f721efc3a587fb108605a48c0805d004d00e607187e8806700a450a820708a21ee442187fb0e961c14903814524ce0d54995816b0aea077c6ae8ddc805b2d3c54782ab22de31440148a1501e603541d880bf0416080c38c81610a8a151c7468c0d0a2613a462484e5189e310c37e814523c2215442c88570ff61f740ce8789240e13cc148402985662d3c0148bef151e08140198c0d22de4b446288c4f0b7a1b843dc8c490ff614b4746802d0dce310c96790a0806700e40218af10066310c0258c0d01222a3c96887c1189e314490687b90ff622ac20b404b951e00cc621814515e207f460684d7009a0e241de86250f721d2c421816b025a4b44627870501e20d540b4932b0aea4952019caf1181a139401692d101c61f042898533185631441c68a8f03fa313c3c987bd0eb202e43da878b0f721e7c01985df047a263c6848da104c208dc0258bc905a20eb412281c1025a04fa025cc4f181a02445478c810d4e0af49378ba924860bcc07e40398072010e1598bee80730eec014c0290f5900b627281e0805702f40534029951e0cd401982b317de0254102833d189e00ac0168af1005230ac01c82b118a100e62de83170f6a2f243c582cd1b4208dc393402d951e0cf46278205066a01cc8b78bc918a20df413185bd0f6a1e2c3d3829906be08dc15e872680572a3c1598bef067a313c102809500660cd40ed80dd185600a4578807322de2f24628837d04c61a341b185bc805302541598bef0c9a0924547820500661ba4158832b18a216f43da87a723422f24946827a804f1c041d5932b24ce0d5431f85751bba164430e8823104a42bc3b280271032176c059400b805200b403485fb00724c2412e800b04ae056401d802b04a20adc2f98233032e023201cc351001600ac2758069005a00a436682af05b600e42e0804307321a9c29940438b6a00a401686cd00d234bc73486930d5100e6016800b005601a42fd85f904a2097401482db068a0bcc12b815900760bc415b80250be604f410b81bd097a14a40eb805508c100b60148069001600ac2fc85fb056e00940168351007217142e386bd038500e61a8802d00520974034800b00560abc12885f90bf60ad412b82b70be613ac18791cb05e205f408880390086410c3b58825020e16fc24f88e71bba12ec7fc90010952400a01cc1070fe21f9404d402da09601a2014c0690bf600a4984825700d217e42fd804b04e20d141a8803900520974005802b055e094415a82b7004a17cc19a820d1cd2472c06d80b701a2144c0da809f23da49ec660812505b24c74342805308b600b4017852917aa304459e879b124d014e13581d701de39247a6809d11e606da025c345007200a412e8069001600ac12885f904ae0adc01285f3009604dc17c81390076083473491cb016e1a4c89d81b3005a045416185e711ce008445c402d80ea00b201cd16f00530974034800b005609442fc85fb056a095c15b80250be600a42e285c7019a00ec0cb835101922af434e85dd054e07ec494808c805300a412e80690016095c15b80cd007600ac12885f3032e0322014c069001600ac15a88a0801700a42c1800b19f100a60af800b00a6097403482b70112033412b917500f2425c01c82510bf217ec15a85f306a20d14138809f04e600a42998059019206bc46e405987aa01f445280f70345014e03485f90bf60d441ab400b807245d403482b7011203342c182510bf217ec15a8257004a17cc2e282fd07ca322c00a8017005e182c17580c30016037c0bd80f50812050437780530d8e0b843178373088a239c0648ebb1d2a125402c405384a201a415b80250b0645d407a8409028218ec2fc80cb09ae17141f280150c160224066803904ae030c005817b01be097414185fb05fa005c175802f19160ad42f9833504e2027c02988e7000600a43eb8065015607341168a6304d9019610c8ec31d763abc75c8e950aea019207ac01122e9030e03485c5007245d42c182510bf217ec15b80250896066c14f840903b1002e03482b5056e0224100807d0b8a0f9400a860b005e160c01282510bf645d42fc82fd0072033415782570be60cd400884d70812032c0a086ef00162a64640810123ce0af417087d702de1f8c0d3811903064b7408d80c31486) (ReplayFast.packedGroup 6 0x94c0218003081a179402585fb005216d4010804f0ba1008601686530016490c01085fb008617940018029056a0adc03684e3081a012c2da86ef004a002c3f9800b06ae03641118210805b010c00182b7081a1472014c40d03ee13040d4402184b2000e021800b0006003600d8d8504bd000e127804300061ca4260859f2372012c00582af0bf60ad401c813d068233d411c85590b061604006802104221fe40164021863a00362cf91b900ee0adc012803d039600343f181ef01ce228c057814e801b0adc2cf91b903961ca426085e5018a02c40fa800d0376472a006c0af0a7a065c07540038bf6002c021840900360ad415b82af049e33d40148035019a00ec15b802507ea04142c085730016179402186ef031216d41a0804b0d2610242f98003015a02c4057800d060a0b3440e86a902521f0c27f802117e2314c04181ad15e5008620e83691b6e1522001c2b7019a002c2f2804307ea00940c483f30812012c3f180d303d207cc1978003090a467429990e3074e017c41a4003856e033402184090016066415b800300861024025800b059a0e9c02f87c30042020c079890517e21e145e540358052002c02186ef0b6a102400d82af19ea012c34980410fc607cc19782cd005b3a34354402185ba00d40bc8435005a072c01040418bca012c34980290dde07c415b802507ea04142c0800b0086102400d82af19ea093c0568455060a0c8c067400d8dde002c16e803502f2110c0bb817f0f920032014c00b0086102400d82af19ea17941a0824f056a012c1fb81f707720c94014858100820adc01287e303de039c1bc83050612228c1d3404180961a4c0568040806b3f1c48b8fb68053002c021840900360abc67a85e503ee0c941a0804b0ba216dc3f181ef07e6028c12783f707720ad434982b7004a00d40148863008100a60058e8d061600a44518054806b010c02585d10b6e0fd41fb80348097010c005811f00a6179402b801b1092012a02bc0530bca171c02182b7004a002c036840d04ce0f24453837109d5014e021811f0e160adc012800b00a6006c036840d24ee0f24271823104ca39841ff8cab056a1aec35c82cb097601ac24f807080a7010c2e387a9114e04f2021c011008501269aa91008087010c394800b0092470c215825e8093002c0218729009e01242fd85f90036074c04b81a90b360e4488c823b125210f2027c00b0aaa160c0e940438086013c02982590016490c47782af056a0adc00592772096007c888804510fa051a029c00b0629013e15785fb0bf2010c127803919ea1f142c0831d060214fa024ccab0802358400d40438022012412985fb26120adc066805700a6002c477804f009211bc03682b723be010a02bc5fb009201b41c184ef1ab1013e12c8049809e015c21582af009e002c024825e80af0abc027800b00360c1c024c72900921f12027c4190016040c15b8025009d014e2638053001645d4162846f0035014e263805308560c1a029c00b056e097c03685fb056a04f411c845723be4c2410840498016012417290df00970abc67a4049a68e179415a84c7058a002c1578039027a02642c0821106ce11f47334043a2ea002c021801b055e1f12021d0cf22ea0adc005851d008617ec187822308ee020a021c2b500160124867804308f611da024c2b50016131c162804900861a4c211805b021e08cc789404980160d72021c071123501060058423060900e62cf800b0bf217ec1578132806b100c8ce81e90fc5005e2078087004a00d42c1800b0e2e00e42e28e0922c6003c00b86b9022e183440080010b32040a01cc00f02a6036a01ac5cf0063160c005870d22ea0044960828f0b9a09542078c8b1c1216d40008017044a097a00bc00b061245d40178153002d00be00592fc805b00b42578348805b024c24c9086801b102c006402b87da003a00bc58324d500561b7836b0609004e2cb934b0631003e00591c7023e322c1f8800f00260f94704802f002e00ac00a843900c23a12009c00f07e2322c08f91c70016382484b8013088a00ae71d8e271c5a38e405a8e328027471c2c190b5001e005c024400f9c12003c1f88c8b023e471c0098031005a11147f0802b1fc500b68e3811f19160fc40078013005a00c684b8ec11d6e3a54761860100ad00b68e3800f0026322c21c80151fb2005c016401580164bec110401380163ac422284391f7a3ee40208220801f005c00783f11916471c2c190b5002a089c005825f197200d40188583216a004c113800b007206c42e780b70b660abc2fd824d044a0c2201cc22700164bea01ac00b0b060394186400f802e00d4645811f238e002c8ba8087007217cc098800f08d611941ee400f810e17cc2e7800b0dc60aa40a98395001d00e62bc8035003200cc086903905523bbc94e8193010500ce01a822f0ed620942a4826f0cc203dc04280928033377492a882308ce01fa00bc583216a005c00c803300721a4c05b912f020a083a01cc0330b0642d400c80170e1617142fc83b505d61a6c1534033a2ea160c85a8017051e03a4897403180623cdc8268f9f202a423484a8163051220aa018c031087e3cb475482691e7500c68448f8f04d24212016cfdb1faa031c7a1402ba38e3afc018811f1fa615d433080f703a100a60e481c50605009e3198375261a43fc0f280fa801f)) (q (ReplayFast.packedGroup 6 0x6c00740018e1a45bc00a800700160e54008801f0042004c3bd80ed23e223442f78c6904fe47cc00c801714620fac35e88fd058a002400088f6800f007c01080030d8e001c40940138026188c386852b0a8a0794269865d269e007c2db8023003a03a489a8485005100762758005004a17bc00840138c4616dc386852b0a8a0794269865d001618cc27384850046004c184401b81d2007400d800d003e009c4094029801600bc06d8308804f1af40314003800600c2007c003001d00660018018800b000c00240178006005a008c0030021006e0a9801a804b11fc25e82348047000c31b401b8006006a010c00304a900260de81f6800b0024002401f80060a3a00ec0030039002611484650011003e00781c6803b003c11f401b801e0f6200cc00f043d005e0078246800f001c0a44015801e0332008c00f0575002600789fe800f003c0124005800e002c0028a7d0012308c026801500222b6c9978bdb23ee08141c5807317821a342909198802301340048c2314fa002c0038193025e07f40088bdb220e0e4c5e0803f04c60aac5bb40158012308c53e80050016001c00a8adb025e07f4292810d00222f6c883839317821ddc3aa874b002e0bfc10a8c14802f136c84f40118012308c0088a7c802b01340048c2314fa00149978bdb040a00542968016802b03e40024009809a4c448b7868717b629f456d81fd000a002c003852301824a643a987b7077a0f5c8fb4005984200545ed870500322b6c005800714fa0014940812f09b200240868c1502862e7c94690df1782075417282ed06fe0b440289027095240b200ac0152622308a00ac019002a29f200cc00b003200141cf910680333084003800b14fa4a048b78c230c420114275801b220e2f6c1028a63003219041c08b9f251a2f0200dca7d250245bc6118c2106f600641cf8bda8033001c3108a7d077e081453187b70db22084290844e802f1b8460d40159842001c56d8b410dfa188494d4011840a1c0435583bb0f760f0c3de875915b6004400385252531004656d80c10099003e0058046801b000c2e74005800a4bfa001c00d001e00142c08003002e042a006c5f9001e00140018411014200140018411001e0adc2c0843b0bf617e48b7818526920032007c00f04b20042007c0050006105c00784128023006c15b80250006001400a85d102aa16dc67c86930022003c209825302821bbc04582af022217cc0058019019a03bc8e5820d263a4bdc0df81590241006e00280030022003c2098253011e04442fd82b70be6002c8b780cd00320d6c8184015800a000c2c1841304a616142e385730016006c00a80ad0be6006616185e7003a20a400c877108a500762d283e1024d00664118829215e1dc40b38f0d1e1e34dc7644015803600140a980030b06006420982b5011e161415b800b206239a400a8029120a055c05f8467026a30b200ac01b000a054c001858301d20064209808b055e0ad404785850b8e15642ab85f9056e002c734820d00520454240801d0542466c08e80152591007641a8ed7003a1ab40a3401d833e3b5c233890a80370014001858301d2104c04582af011e094c2c282b7004a033493d80210039006600280030b06104c04582af011e161415b802501d2006c00c80cd24f6007607781812396083497b815924fe09e200cc0190b06002c0cc4019800a000c2c18413011e16142ac85550bf2002c00c81148037001400185830826023c2c285590aaa002c3488029003311747349030800b17ec00c82b7004a002c15a904b2612033400288a10036180c33f82410aae16e40138233032e3c1200dc00b003217ec82582b7000a151c0f29309019a0ad4450801b0b6a16e400f8197008a3c144318838803700642fd85470016412c15b800503ce4c2406681b1060e006c00f80448037002c00c904b056e00140d882b50006006c41c85590b0239ac40e9135003e065c7998ebd1e263c6c17781352195006e01286d710710066015800300160ad415b8025004603340cb802d00321a4404093490a5613fc27d8187060e228400d80a51176054453b8bd502da246a00dcefd1e063c2c2ca8eb2803300ac15a8023056e03340cb802d0bf2006431186931142006c1d3813a80371c5c8a5818f21c6140429e84bd0356082417a82d680331c5c015800b056a000c01182b7019a065c01685f3118a32b400e9111003600cc6408019157a3bfa019c003118a16dc005835b014a115c05b8195103a03fa00ccc81157a3c247178efd006e15dc00c402d805600a467288130016001429940298006179408a869080471c5c0018e8d0226008c15b80252396061c106802b0006002c3488029036623ec03781990e2e3a3400582b500060ebc275836d107100a600582b7004600948e5818704a600a41518159061900a600582b722de00ac00181d7004a472c0c386930e2e3a342f9824f041a00a40918487035609d49484029821204447248479036e23a400c803280470adc01291cb030e45bc34987171d1a00ac001800b0be6006c28e83b72222019c24387d70d22075c12c81090a51008600185e50d220adc00580a90092006a006c5b70e7a339465685d1218a008c11540038006003402580b70086002c20684090042006a006c0030086002c9a3800d0006437402580b6804301dc20140038006) (ReplayFast.packedGroup 0 0x6916f002a000c0038001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30006 : (runProg 6 (evenMask 217) (s30006,get4 s30006 0) p30006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,Z7366,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R (R Z4861 u36 36) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z5763 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2921 49),Z6658,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z4024 u106 106),Z7770,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),(R (R Z5020 u36 36) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z5957,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3122 u116 116),Z6852,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u88 Z391 88),Z4322,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1334 90),Z5190,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2330,Z6130,Z2330,Z2330⟩,⟨(R u63 Z3268 63),Z6984,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4646,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R Z5492 u106 106),Z1504,Z1504⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6410,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3521,Z7132,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3774,Z7626,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4897,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1887,(R Z5786 u36 36),Z1887,Z1887⟩,⟨Z2977,(R Z6706 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z218,(R Z4090 u76 76),Z218,Z218⟩,⟨(R u88 Z1158 88),(R Z5077 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2149,Z5999,Z2149,Z2149⟩,⟨(R u127 Z3163 127),Z6891,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4423,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R Z5355 u86 86),Z1377,Z1377⟩,⟨(R u38 Z2365 38),Z6170,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3320,Z7010,Z3320,Z3320⟩⟩,⟨⟨Z690,Z4700,Z690,Z690⟩,⟨(R u90 Z1539 90),(R Z5615 u36 36),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2645 u116 116),Z6474,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3578,Z7169,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z7663,(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5838 u106 106),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u63 Z3025 63),Z6733,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4152 u36 36),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1248,Z5132,Z1248,Z1248⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨Z3215,(R Z6914 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z517 15),Z4510,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5379 u36 36) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6222 u116 116),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3412,Z7043,Z3412,Z3412⟩⟩,⟨⟨Z713,(R Z4752 u86 86),Z713,Z713⟩,⟨Z1629,(R Z5669 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z6538,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,Z7243,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,Z7726,(R u1 Z101 1)⟩,⟨Z1023,(R Z4991 u76 76),Z1023,Z1023⟩,⟨(R (R Z2028 u104 104) u111 111),Z5872,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3086,Z6760,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),(R Z4263 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),(R Z5165 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6082,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3242 63),Z6959,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z577,(R Z4560 u36 36),Z577,Z577⟩,⟨Z1470,(R Z5417 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6290,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,Z7109,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z739 15),(R Z4798 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5725 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z2834 127),Z6582,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3690,(R Z7287 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3730,Z7429,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R Z4876 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1846,(R (R Z5768 u36 36) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2943 113),Z6670,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4040,(R Z7816 u116 116),(R u84 Z173 84)⟩,⟨Z1082,(R Z5034 u76 76),Z1082,Z1082⟩,⟨Z2135,Z5963,Z2135,Z2135⟩,⟨(R u63 Z3126 63),Z6870,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z406,(R Z4330 u36 36),Z406,Z406⟩,⟨(R u90 Z1338 90),(R (R Z5320 u86 86) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2342 u111 111),Z6138,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3291 127),(R Z6989 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4656 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,Z5596,Z1514,Z1514⟩,⟨(R u113 Z2577 113),Z6419,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3531,Z7144,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7635,(R u65 Z31 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4909 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1913,(R Z5818 u106 106),Z1913,Z1913⟩,⟨(R Z2990 u26 26),Z6715,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4102 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z5082 u86 86),Z1181,Z1181⟩,⟨Z2153,Z6011,Z2153,Z2153⟩,⟨Z3175,(R Z6898 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1387,(R Z5362 u86 86),Z1387,Z1387⟩,⟨(R Z2371 u48 48),Z6190,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3326,Z7022,Z3326,Z3326⟩⟩,⟨⟨Z694,Z4724,Z694,Z694⟩,⟨Z1553,(R Z5635 u106 106),Z1553,Z1553⟩,⟨(R (R Z2672 u20 20) u36 36),Z6494,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3591,Z7192,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z7679 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z951 84),(R (R Z4951 u76 76) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z5844 u106 106),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4164 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R Z5138 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,Z6051,Z2230,Z2230⟩,⟨(R u118 Z3221 118),Z6922,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4526 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u84 Z1425 84),(R Z5396 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2509 49),Z6234,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z7052,Z3432,Z3432⟩⟩,⟨⟨Z717,(R Z4761 u106 106),Z717,Z717⟩,⟨Z1655,(R Z5690 u106 106),Z1655,Z1655⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6550,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3639,Z7249,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3971,Z7744,(R u65 Z116 65)⟩,⟨Z1031,(R Z5004 u76 76),Z1031,Z1031⟩,⟨(R u40 Z2040 40),Z5891,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3096,Z6789,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),(R Z4271 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1322 90),Z5170,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2285 112),(R Z6090 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3249 127),Z6970,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z585,(R Z4570 u36 36),Z585,Z585⟩,⟨Z1481,Z5443,Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6310,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7114,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,Z5731,Z1782,Z1782⟩,⟨(R u127 Z2847 127),(R Z6591 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,Z7297,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7464,(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4883 u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5773 u36 36) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2953 113),(R Z6678 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4058 u76 76) u86 86),(R Z7841 u116 116),(R u84 Z186 84)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5040 u76 76) u106 106),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2141,Z5982,Z2141,Z2141⟩,⟨(R u63 Z3138 63),Z6880,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4344 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,(R (R Z5342 u36 36) u86 86),Z1343,Z1343⟩,⟨(R Z2347 u111 111),Z6150,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3295 127),Z6995,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,(R Z4664 u106 106),Z669,Z669⟩,⟨(R Z1525 u26 26),(R Z5601 u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2597 49),(R Z6438 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,Z7151,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,Z7646,(R u1 Z36 1)⟩,⟨(R Z889 u26 26),(R Z4919 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1920 u102 102),Z5823,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u90 Z2998 90),Z6721,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4126 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),(R Z5095 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2158,(R Z6018 u116 116),Z2158,Z2158⟩,⟨(R Z3199 u54 54),Z6905,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4474 u36 36),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R Z5367 u86 86),Z1392,Z1392⟩,⟨(R u112 Z2390 112),Z6199,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,Z7027,Z3352,Z3352⟩⟩,⟨⟨Z702,(R Z4738 u76 76),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5642,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2724 u54 54),Z6503,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3602,(R Z7199 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7691,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1984 40),(R Z5851 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3057 127),Z6743,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4172,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),Z5147,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2238 u111 111),Z6062,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3232 63),Z6933,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5401 u86 86) u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2518 49),Z6254,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩,⟨⟨Z721,Z4767,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z6558 u116 116),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩,⟨Z3645,Z7256,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u86 86),Z7755,(R u65 Z127 65)⟩,⟨Z1039,(R Z5010 u76 76),Z1039,Z1039⟩,⟨Z2084,Z5915,Z2084,Z2084⟩,⟨Z3109,Z6833,Z3109,Z3109⟩⟩,⟨⟨Z353,(R Z4290 u86 86),Z353,Z353⟩,⟨(R u90 Z1326 90),(R Z5175 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2312,Z6102,Z2312,Z2312⟩,⟨(R u127 Z3254 127),Z6974,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4622 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1494,Z5463,Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6319,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z7120,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),(R Z4849 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R Z5736 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,Z6610,Z2855,Z2855⟩,⟨Z3704,Z7338,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7587,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5778 u36 36),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2961,(R Z6690 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R Z4074 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R Z5054 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2145,Z5991,Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z6886,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5350 u86 86),Z1364,Z1364⟩,⟨Z2355,(R Z6158 u116 116),Z2355,Z2355⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7000,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z682,Z4674,Z682,Z682⟩,⟨(R u90 Z1532 90),Z5607,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),Z6455,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,Z7162,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,Z7654,(R u1 Z40 1)⟩,⟨Z934,(R (R Z4940 u76 76) u86 86),Z934,Z934⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5831,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z3012 u106 106),(R Z6728 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u38 Z256 38),Z4140,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 Z1228 88),Z5125,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2214,Z6030,Z2214,Z2214⟩,⟨(R u118 Z3208 118),Z6909,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u90 Z502 90),Z4490,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1401,(R Z5372 u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6211,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3370,Z7033,Z3370,Z3370⟩⟩,⟨⟨Z708,(R (R Z4744 u76 76) u106 106),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5661,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6519,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3616,Z7230,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,Z7704,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4981 u36 36) u76 76),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2022,Z5856,Z2022,Z2022⟩,⟨Z3068,Z6749,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z314 15),(R Z4254 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1287,(R Z5152 u36 36),Z1287,Z1287⟩,⟨Z2245,Z6070,Z2245,Z2245⟩,⟨(R u63 Z3237 63),Z6941,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4548,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1453,(R Z5406 u86 86),Z1453,Z1453⟩,⟨(R u113 Z2527 113),Z6270,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4792 u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5712 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6570,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7269 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z4008,Z7762,Z141⟩,⟨Z1048,(R (R Z5015 u36 36) u76 76),Z1048,Z1048⟩,⟨Z2108,Z5939,Z2108,Z2108⟩,⟨(R Z3118 u116 116),Z6838,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4307 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1330 90),Z5180,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z6979 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4632,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,(R Z5481 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6338 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7125 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4854,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1799,Z5742,Z1799,Z1799⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6619 u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3718,Z7353,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,Z7369,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z4862 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R Z5765 u36 36),Z1814,Z1814⟩,⟨(R u49 Z2927 49),Z6659,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4030,Z7804,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),(R Z5030 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z5958,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3123 u116 116),Z6855,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u88 Z393 88),Z4326,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1335 90),(R Z5314 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2338,Z6131,Z2338,Z2338⟩,⟨(R u63 Z3269 63),Z6986,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4650 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,(R Z5493 u106 106),Z1508,Z1508⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6411,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3524,Z7133,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,Z7629,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4901,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5787 u36 36),Z1897,Z1897⟩,⟨Z2979,(R Z6707 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4092 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),(R (R Z5078 u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2150,Z6006,Z2150,Z2150⟩,⟨(R u127 Z3164 127),Z6895,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4426,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R Z5356 u86 86) u106 106),Z1381,Z1381⟩,⟨(R u38 Z2366 38),Z6174,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3323,Z7012,Z3323,Z3323⟩⟩,⟨⟨Z691,Z4702,Z691,Z691⟩,⟨Z1542,(R Z5616 u36 36),Z1542,Z1542⟩,⟨(R Z2669 u20 20),Z6478,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3582,(R Z7171 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7673,(R u1 Z45 1)⟩,⟨Z943,(R (R Z4946 u76 76) u86 86),Z943,Z943⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5840 u106 106),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u63 Z3035 63),Z6735,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z275,Z4158,Z275,Z275⟩,⟨Z1254,Z5135,Z1254,Z1254⟩,⟨Z2224,Z6042,Z2224,Z2224⟩,⟨(R u118 Z3217 118),Z6916,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4516 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1421 90),(R (R Z5380 u36 36) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6223 u116 116),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3417,Z7045,Z3417,Z3417⟩⟩,⟨⟨Z714,Z4757,Z714,Z714⟩,⟨(R Z1630 u24 24),(R Z5671 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2745 113),Z6539,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,Z7244,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R Z7727 u116 116),(R u1 Z102 1)⟩,⟨Z1025,(R Z5000 u76 76),Z1025,Z1025⟩,⟨(R Z2029 u111 111),Z5879,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3087,Z6763,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z335 79),(R Z4266 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1319 90),Z5166,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6083,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u63 Z3244 63),Z6960,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,(R (R Z4562 u36 36) u106 106),Z579,Z579⟩,⟨Z1471,Z5431,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6302,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z7110,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z4806 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u106 106),Z5726,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2837 127),Z6586,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3691,Z7289,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3732,Z7439,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4878,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1848,(R (R Z5769 u36 36) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2946 113),Z6671,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4044,Z7836,(R u84 Z177 84)⟩,⟨Z1084,(R Z5035 u76 76),Z1084,Z1084⟩,⟨Z2138,Z5966,Z2138,Z2138⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4338,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1339 90),(R Z5324 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2343 u111 111),Z6139,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3292 127),Z6991,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4661 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,Z5597,Z1515,Z1515⟩,⟨Z2594,Z6426,Z2594,Z2594⟩,⟨Z3536,Z7146,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,Z7638,(R u65 Z32 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4910 u76 76),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1917,(R Z5820 u106 106),Z1917,Z1917⟩,⟨(R Z2991 u26 26),Z6716,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5085 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2154,Z6013,Z2154,Z2154⟩,⟨Z3177,Z6900,Z3177,Z3177⟩⟩,⟨⟨Z460,Z4466,Z460,Z460⟩,⟨Z1388,(R (R Z5363 u36 36) u86 86),Z1388,Z1388⟩,⟨(R u112 Z2377 112),Z6194,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,Z7023,Z3327,Z3327⟩⟩,⟨⟨Z695,Z4732,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6495,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3593,Z7196,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7681,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4953 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z5845 u106 106),Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z6739,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4166,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R Z5141 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2235,Z6054,Z2235,Z2235⟩,⟨Z3222,Z6924,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z530 15),(R Z4527 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u84 Z1429 84),(R (R Z5397 u86 86) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),Z6242,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z7057,Z3434,Z3434⟩⟩,⟨⟨Z718,Z4762,Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6551,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,⟨Z3641,Z7251,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u76 76),(R Z7745 u116 116),(R u65 Z117 65)⟩,⟨Z1032,(R (R Z5005 u76 76) u106 106),Z1032,Z1032⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5903,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3100,Z6792,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),(R Z4282 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1323 90),Z5171,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6091 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z588,(R Z4578 u36 36),Z588,Z588⟩,⟨Z1482,(R Z5447 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6311,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R Z7115 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z745 79),Z4838,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z5732 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),Z6598,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,Z7322,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,Z7475,(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4884 u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5774 u36 36),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z6679 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4059 u76 76) u86 86),Z7845,(R Z189 u76 76)⟩,⟨Z1129,(R (R Z5041 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2142,Z5986,Z2142,Z2142⟩,⟨(R u63 Z3139 63),(R Z6882 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4346,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,(R (R Z5345 u86 86) u106 106),Z1355,Z1355⟩,⟨Z2348,Z6151,Z2348,Z2348⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6996,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z671,(R Z4668 u106 106),Z671,Z671⟩,⟨(R u90 Z1527 90),Z5602,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2598 49),Z6446,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3555,Z7158,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,Z7647,(R u1 Z37 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4920 u76 76),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R Z1922 u102 102),Z5826,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u90 Z3004 90),Z6722,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4127 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5116,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2189,(R Z6019 u116 116),Z2189,Z2189⟩,⟨Z3200,Z6906,Z3200,Z3200⟩⟩,⟨⟨(R Z483 u26 26),Z4482,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R Z5368 u86 86),Z1393,Z1393⟩,⟨(R (R Z2399 u102 102) u106 106),Z6202,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3357,(R Z7028 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z704,(R Z4740 u76 76),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5653 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6510,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3613,Z7201,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7694 u116 116),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4964 u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2015,(R Z5852 u106 106),Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z6744,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,Z4180,Z300,Z300⟩,⟨(R u90 Z1267 90),(R Z5149 u36 36),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2240 u111 111),Z6063,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3233 63),Z6935,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4534,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1438 84),(R (R Z5402 u86 86) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2524 49),Z6255,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7070,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z4786 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5709 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),(R Z6559 u116 116),(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩,⟨Z3647,Z7261,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R Z7756 u116 116),(R u65 Z128 65)⟩,⟨Z1043,(R Z5011 u76 76),Z1043,Z1043⟩,⟨Z2104,Z5923,Z2104,Z2104⟩,⟨Z3110,Z6834,Z3110,Z3110⟩⟩,⟨⟨(R u40 Z357 40),(R Z4294 u86 86),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u90 Z1327 90),(R Z5176 u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2313,Z6103,Z2313,Z2313⟩,⟨(R u127 Z3256 127),Z6976,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4624 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R (R Z5466 u36 36) u106 106),Z1495,Z1495⟩,⟨Z2541,Z6326,Z2541,Z2541⟩,⟨Z3498,Z7122,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4851,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R Z5737 u106 106),Z1796,Z1796⟩,⟨Z2859,Z6611,Z2859,Z2859⟩,⟨Z3706,Z7343,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7596,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4889,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5780 u36 36),Z1871,Z1871⟩,⟨Z2965,(R Z6691 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),(R Z4078 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),(R Z5073 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z5994,Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z6888,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5351 u86 86),Z1366,Z1366⟩,⟨(R u38 Z2356 38),(R Z6159 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩,⟨⟨Z683,Z4684,Z683,Z683⟩,⟨(R u90 Z1533 90),(R (R Z5610 u36 36) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),Z6458,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,Z7163,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,Z7655,(R u1 Z41 1)⟩,⟨Z935,(R (R Z4941 u76 76) u86 86),Z935,Z935⟩,⟨(R u38 Z1929 38),Z5835,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3018,Z6730,Z3018,Z3018⟩⟩,⟨⟨Z261,Z4142,Z261,Z261⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5127,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2217,Z6031,Z2217,Z2217⟩,⟨(R u118 Z3211 118),Z6911,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4494,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5374 u36 36) u86 86),Z1404,Z1404⟩,⟨(R u112 Z2492 112),Z6214,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3393,(R Z7035 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z710,(R Z4745 u76 76),Z710,Z710⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R Z6522 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,Z7233,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,Z7718,(R u1 Z91 1)⟩,⟨(R u84 Z1010 84),(R Z4983 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5860,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3071,Z6753,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z317 15),(R Z4255 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1315 90),(R Z5154 u36 36),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2246,Z6071,Z2246,Z2246⟩,⟨(R u63 Z3238 63),Z6942,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z567,Z4550,Z567,Z567⟩,⟨Z1464,(R Z5409 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6274,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z7106,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R Z4793 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5714 u36 36),Z1712,Z1712⟩,⟨(R u63 Z2820 63),Z6571,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3663,Z7271,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z146,(R Z4012 u36 36),(R Z7763 u116 116),Z146⟩,⟨Z1064,(R (R Z5016 u36 36) u76 76),Z1064,Z1064⟩,⟨Z2109,(R Z5943 u116 116),Z2109,Z2109⟩,⟨(R Z3119 u116 116),Z6842,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4308 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1331 90),Z5181,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2326,Z6122,Z2326,Z2326⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6981,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4640,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z5488 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6346,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7127,Z3506,Z3506⟩⟩,⟨⟨Z758,Z4857,Z758,Z758⟩,⟨Z1800,Z5752,Z1800,Z1800⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6627,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3719,Z7354,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z7387,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R Z4863 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R Z5766 u36 36),Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R Z6662 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4032,(R Z7805 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨Z1075,(R Z5031 u76 76),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z5959,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3124,Z6857,Z3124,Z3124⟩⟩,⟨⟨(R u88 Z396 88),Z4327,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u90 Z1336 90),(R Z5315 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2339,Z6134,Z2339,Z2339⟩,⟨(R u63 Z3271 63),Z6987,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1509,Z5587,Z1509,Z1509⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6414,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3527,(R Z7134 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7631 u116 116),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4905 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5788 u36 36),Z1911,Z1911⟩,⟨(R Z2987 u26 26),Z6713,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4098 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R Z5080 u86 86),Z1168,Z1168⟩,⟨Z2151,Z6007,Z2151,Z2151⟩,⟨(R u127 Z3165 127),Z6896,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4428,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5360 u86 86),Z1382,Z1382⟩,⟨Z2367,Z6182,Z2367,Z2367⟩,⟨Z3324,(R Z7013 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z692,Z4704,Z692,Z692⟩,⟨(R u90 Z1545 90),Z5627,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6482 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3585,Z7173,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7677,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z4949 u76 76) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5841 u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u63 Z3037 63),Z6736,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,Z4160,Z284,Z284⟩,⟨(R Z1256 u26 26),Z5136,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2225,Z6043,Z2225,Z2225⟩,⟨(R u118 Z3218 118),Z6917,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z519 15),Z4522,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5381 u36 36) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6230,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3418,Z7047,Z3418,Z3418⟩⟩,⟨⟨Z715,(R Z4758 u36 36),Z715,Z715⟩,⟨(R Z1631 u24 24),Z5686,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 Z2781 118),Z6546,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3633,(R Z7245 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R Z7731 u116 116),(R u1 Z104 1)⟩,⟨Z1026,(R Z5001 u76 76),Z1026,Z1026⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5883,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3091,Z6782,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z340 79),(R Z4267 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1320 90),Z5167,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2273 112),Z6086,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3247 63),Z6961,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,(R (R Z4564 u36 36) u106 106),Z580,Z580⟩,⟨Z1478,Z5432,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6306,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7112,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),Z4827,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5727,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3692,(R Z7291 u116 116),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7440,(R u1 Z9 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4881,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1853,(R (R Z5771 u36 36) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2947 113),Z6674,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4046,(R Z7837 u116 116),(R u84 Z179 84)⟩,⟨Z1093,(R (R Z5036 u76 76) u106 106),Z1093,Z1093⟩,⟨Z2139,Z5970,Z2139,Z2139⟩,⟨(R u63 Z3128 63),Z6874,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4340,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1340 90),(R Z5340 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2344 u111 111),Z6146,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6992,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4662 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R Z5598 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2595 49),Z6430,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3540,Z7148,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7642,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R (R Z4911 u36 36) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5821 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2992,Z6719,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4118 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5086 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2155,Z6014,Z2155,Z2155⟩,⟨Z3196,Z6901,Z3196,Z3196⟩⟩,⟨⟨Z470,Z4470,Z470,Z470⟩,⟨Z1389,(R Z5365 u86 86),Z1389,Z1389⟩,⟨(R u112 Z2378 112),Z6195,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,(R Z7024 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z696,(R Z4733 u76 76),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5637 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6498,Z2700,Z2700⟩,⟨Z3594,Z7197,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7682 u116 116),(R u65 Z67 65)⟩,⟨Z969,(R Z4954 u76 76),Z969,Z969⟩,⟨(R u40 Z1978 40),(R Z5846 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3051 127),Z6740,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4168,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),Z5142,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2236 u111 111),Z6058,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u118 Z3223 118),Z6927,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4528 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5398 u86 86) u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u49 Z2514 49),Z6246,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,Z7058,Z3437,Z3437⟩⟩,⟨⟨Z719,Z4763,Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6554,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩,⟨Z3642,Z7253,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,Z7747,(R u65 Z118 65)⟩,⟨Z1037,(R Z5006 u76 76),Z1037,Z1037⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z5907,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3101,Z6817,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4286 u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R Z5172 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z6972,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z590,(R Z4580 u36 36),Z590,Z590⟩,⟨Z1490,(R Z5457 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6314,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,Z7117,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R Z4839 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z5733 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,Z7331,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3747,(R Z7483 u116 116),(R u65 Z20 65)⟩,⟨Z811,(R Z4886 u106 106),Z811,Z811⟩,⟨(R Z1868 u116 116),(R Z5776 u36 36),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2956 113),Z6686,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,(R Z4062 u76 76),(R Z7850 u116 116),Z194⟩,⟨Z1141,(R Z5042 u76 76),Z1141,Z1141⟩,⟨Z2143,Z5987,Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z6884,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5346 u86 86),Z1356,Z1356⟩,⟨(R u38 Z2353 38),Z6154,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3297 127),Z6997,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z676,(R Z4670 u106 106),Z676,Z676⟩,⟨Z1529,Z5603,Z1529,Z1529⟩,⟨(R u49 Z2610 49),Z6450,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,Z7159,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,Z7648,(R u1 Z38 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4937 u76 76) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5827,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u90 Z3006 90),Z6725,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z247,Z4130,Z247,Z247⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5117 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2191,Z6026,Z2191,Z2191⟩,⟨(R Z3201 u54 54),Z6907,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4486 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,(R Z5370 u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6203,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,Z7030,Z3359,Z3359⟩⟩,⟨⟨Z706,(R (R Z4741 u36 36) u76 76),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5655,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6514,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3614,Z7226,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z7696,Z87⟩,⟨(R u84 Z1004 84),(R Z4979 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2016,Z5854,Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R Z6745 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4184,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R (R Z5150 u36 36) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2241 u111 111),Z6066,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3234 63),Z6936,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4536,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z5403 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6258,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,Z7071,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z727 15),(R Z4788 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5710 u36 36) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z6566,Z2806,Z2806⟩,⟨Z3649,Z7266,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,Z7758,(R u65 Z129 65)⟩,⟨Z1045,(R (R Z5013 u36 36) u76 76),Z1045,Z1045⟩,⟨Z2105,Z5931,Z2105,Z2105⟩,⟨Z3113,Z6835,Z3113,Z3113⟩⟩,⟨⟨(R u40 Z360 40),(R Z4296 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1328 90),(R Z5177 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2314,Z6106,Z2314,Z2314⟩,⟨(R u127 Z3257 127),Z6977,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4628,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R Z5468 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6330,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z7123,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z5738,Z1797,Z1797⟩,⟨(R u40 Z2876 40),Z6615,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3710,Z7348,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,Z7604,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4892,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5781 u36 36),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2966,Z6698,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z211 1),(R Z4080 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),(R Z5075 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2147,Z5995,Z2147,Z2147⟩,⟨(R u127 Z3154 127),Z6889,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5352 u86 86),Z1369,Z1369⟩,⟨(R u38 Z2357 38),Z6166,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3318,(R Z7006 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨Z1536,(R Z5612 u36 36),Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z6462,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,Z7166,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7659,(R u1 Z42 1)⟩,⟨(R Z939 u20 20),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z1931 38),Z5836,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3023 63),Z6731,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4146,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,(R Z5128 u36 36),Z1235,Z1235⟩,⟨Z2218,Z6034,Z2218,Z2218⟩,⟨(R u118 Z3212 118),Z6912,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨Z1413,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1413,Z1413⟩,⟨(R u112 Z2493 112),Z6218,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3395,Z7041,Z3395,Z3395⟩⟩,⟨⟨Z711,(R Z4748 u76 76),Z711,Z711⟩,⟨(R Z1627 u24 24),(R (R Z5665 u36 36) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2739 113),Z6534,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7234,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7722,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4984 u76 76) u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5861,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3082,Z6754,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z320 15),(R Z4256 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1316 90),(R Z5155 u36 36),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨(R u63 Z3239 63),(R Z6943 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z568,Z4552,Z568,Z568⟩,⟨Z1465,(R Z5415 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6278,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7107,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),(R Z4796 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1736 u36 36),(R Z5715 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2824 63),Z6578,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3677,Z7279,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z152,Z4018,Z7765,Z152⟩,⟨(R Z1070 u86 86),(R (R Z5018 u36 36) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,Z5954,Z2121,Z2121⟩,⟨Z3120,Z6844,Z3120,Z3120⟩⟩,⟨⟨(R u88 Z385 88),(R Z4310 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u90 Z1332 90),Z5182,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2327,Z6126,Z2327,Z2327⟩,⟨(R u63 Z3265 63),Z6982,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z643,Z4642,Z643,Z643⟩,⟨Z1502,(R Z5489 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2550 49),Z6402,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7129,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),Z4858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R Z5761 u36 36) u106 106),Z1808,Z1808⟩,⟨Z2912,Z6654,Z2912,Z2912⟩,⟨Z3722,Z7356,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,Z7422,(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4866 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R Z5767 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z6663 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4038,Z7807,(R (R Z167 u20 20) u36 36)⟩,⟨Z1081,(R Z5033 u76 76),Z1081,Z1081⟩,⟨(R Z2134 u106 106),Z5962,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3125 63),Z6862,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4328,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1337 90),(R Z5316 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2341,Z6135,Z2341,Z2341⟩,⟨(R u63 Z3273 63),Z6988,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4654 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5591 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6418,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3528,Z7136,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7633,(R u65 Z30 65)⟩,⟨Z864,(R Z4908 u76 76),Z864,Z864⟩,⟨Z1912,(R Z5817 u106 106),Z1912,Z1912⟩,⟨(R Z2989 u26 26),Z6714,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4100 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R (R Z5081 u86 86) u106 106),Z1171,Z1171⟩,⟨Z2152,Z6010,Z2152,Z2152⟩,⟨(R u127 Z3166 127),Z6897,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4444 u106 106),Z455,Z455⟩,⟨Z1383,(R Z5361 u86 86),Z1383,Z1383⟩,⟨(R u38 Z2368 38),Z6186,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3325,Z7015,Z3325,Z3325⟩⟩,⟨⟨Z693,Z4706,Z693,Z693⟩,⟨(R Z1550 u86 86),Z5630,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6490,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3589,Z7177,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7678,(R u65 Z63 65)⟩,⟨(R u84 Z949 84),(R (R Z4950 u76 76) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u38 Z1942 38),(R Z5842 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3045 127),Z6737,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4162 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1257 u26 26),Z5137,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨(R u118 Z3220 118),Z6921,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4524,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1424 90),(R (R Z5390 u86 86) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6231,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3420,Z7049,Z3420,Z3420⟩⟩,⟨⟨Z716,Z4760,Z716,Z716⟩,⟨(R u88 Z1643 88),(R Z5687 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u118 Z2790 118),Z6547,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3637,Z7247,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3915,Z7742,(R u65 Z115 65)⟩,⟨Z1027,(R (R Z5002 u36 36) u76 76),Z1027,Z1027⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5887,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3094,Z6785,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),(R Z4270 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1321 90),Z5169,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u112 Z2274 112),Z6087,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3248 127),Z6967,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z581,(R Z4568 u36 36),Z581,Z581⟩,⟨Z1480,(R Z5436 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6307,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7113,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R Z4831 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z6590 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,Z7296,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7441 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4882,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1859,(R (R Z5772 u36 36) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2952 113),Z6675,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4052 u76 76),Z7839,(R u84 Z183 84)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5039 u76 76) u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2140,Z5978,Z2140,Z2140⟩,⟨(R u63 Z3137 63),Z6877,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4342 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5341 u86 86),Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z6147,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3294 127),Z6993,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4663 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,Z5600,Z1520,Z1520⟩,⟨(R u49 Z2596 49),Z6434,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3542,(R Z7149 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7644,Z35⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4915 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1919 u102 102),(R Z5822 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u90 Z2995 90),Z6720,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4125 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5087 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2156,Z6015,Z2156,Z2156⟩,⟨(R Z3198 u54 54),Z6902,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z472,Z4472,Z472,Z472⟩,⟨Z1390,(R (R Z5366 u86 86) u106 106),Z1390,Z1390⟩,⟨Z2384,Z6198,Z2384,Z2384⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩,⟨⟨Z697,(R (R Z4735 u76 76) u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5640,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6502,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7198,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7689,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4955 u76 76),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1983 40),(R Z5850 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3056 127),Z6742,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4170,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),Z5146,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2237 u111 111),Z6059,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3226,Z6928,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),Z4530,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),(R (R Z5400 u86 86) u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),Z6250,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3441,Z7062,Z3441,Z3441⟩⟩,⟨⟨Z720,Z4766,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6555,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩,⟨Z3644,(R Z7254 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,Z7754,(R u65 Z126 65)⟩,⟨Z1038,(R Z5007 u76 76),Z1038,Z1038⟩,⟨Z2083,Z5911,Z2083,Z2083⟩,⟨Z3107,Z6824,Z3107,Z3107⟩⟩,⟨⟨Z349,(R (R Z4288 u86 86) u106 106),Z349,Z349⟩,⟨(R u90 Z1325 90),(R Z5173 u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2300,Z6099,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6973,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4584 u36 36),Z618,Z618⟩,⟨Z1491,Z5462,Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6318,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7118,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z4848,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R Z5735 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),Z6607,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,Z7334,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7577,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5777 u36 36),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2958 113),Z6687,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4072 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z5045 u76 76),Z1142,Z1142⟩,⟨Z2144,Z5990,Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z6885,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5349 u86 86),Z1361,Z1361⟩,⟨Z2354,Z6155,Z2354,Z2354⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6998 u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z677,(R Z4672 u106 106),Z677,Z677⟩,⟨Z1530,Z5606,Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6454,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R Z7160 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,Z7651,(R u1 Z39 1)⟩,⟨Z917,(R (R Z4939 u76 76) u86 86),Z917,Z917⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5830,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u90 Z3009 90),Z6727,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u38 Z251 38),Z4132,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5121,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2212,Z6027,Z2212,Z2212⟩,⟨(R Z3203 u54 54),Z6908,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4488 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,(R Z5371 u86 86),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6210,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3366,(R Z7031 u116 116),Z3366,Z3366⟩⟩,⟨⟨Z707,(R Z4743 u76 76),Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6518,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3615,Z7227,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z7701,Z88⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4980 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2019,Z5855,Z2019,Z2019⟩,⟨(R u127 Z3063 127),Z6747,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4186,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R Z5151 u36 36),Z1280,Z1280⟩,⟨Z2242,Z6067,Z2242,Z2242⟩,⟨(R u63 Z3235 63),Z6940,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R Z5405 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6262,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z7081,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4789 u36 36) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5711 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z6567,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7268,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,Z7759,(R u65 Z130 65)⟩,⟨Z1046,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1046,Z1046⟩,⟨Z2107,Z5935,Z2107,Z2107⟩,⟨Z3116,(R Z6836 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u40 Z366 40),(R Z4306 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1329 90),Z5178,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z6978,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4630,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,(R Z5470 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z6334,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z754 79),Z4853,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,Z5741,Z1798,Z1798⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6618 u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3716,Z7352,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7611,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4893,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1874 38),(R Z5782 u36 36),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2968,Z6699,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4084 u36 36) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R Z5076 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2148,Z5998,Z2148,Z2148⟩,⟨(R u127 Z3162 127),Z6890,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5353 u36 36) u86 86),Z1370,Z1370⟩,⟨Z2358,Z6167,Z2358,Z2358⟩,⟨Z3319,Z7008,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4690,Z689,Z689⟩,⟨(R u90 Z1538 90),(R Z5614 u36 36),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2636 113),Z6470,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7167 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z7662,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z4944 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1933 38),Z5837,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3024 63),Z6732,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4148,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1247,(R Z5131 u106 106),Z1247,Z1247⟩,⟨Z2219,Z6035,Z2219,Z2219⟩,⟨(R u118 Z3214 118),Z6913,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z513 15),Z4508,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5377 u36 36) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6219,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3397,Z7042,Z3397,Z3397⟩⟩,⟨⟨Z712,(R Z4749 u76 76),Z712,Z712⟩,⟨(R Z1628 u24 24),(R Z5667 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),Z6535,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7242,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R Z7724 u116 116),(R u1 Z100 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4986 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5862,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3085,Z6756,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z328 79),(R Z4262 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1317 90),(R Z5156 u36 36),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2258,Z6079,Z2258,Z2258⟩,⟨(R u63 Z3241 63),Z6945,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z576,(R Z4558 u36 36),Z576,Z576⟩,⟨Z1469,(R Z5416 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2530 113),(R Z6282 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,Z7108,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z737 15),(R Z4797 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5716 u36 36),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3689,Z7282,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4022 u106 106),(R Z7767 u116 116),(R Z162 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z5019 u36 36) u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,Z5955,Z2122,Z2122⟩,⟨(R Z3121 u116 116),Z6847,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z390,Z4318,Z390,Z390⟩,⟨(R u90 Z1333 90),Z5186,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2329,Z6127,Z2329,Z2329⟩,⟨(R u63 Z3266 63),Z6983,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R Z5491 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6406,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,Z7131,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z760 15),(R Z4860 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R Z5762 u36 36),Z1812,Z1812⟩,⟨(R u49 Z2920 49),Z6655,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3724,Z7361,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30006 ok30006)
