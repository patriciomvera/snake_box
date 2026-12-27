import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s39700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958111) (lf 846758097832935444) (lf 57349)) (node (lf 121508719730837) (lf 117653516222499) (lf 9003074068540780544074) (lf 121508719730837)) (node (lf 1564855) (lf 138551351017536) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1004423675128807474) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3309861) (lf 1044926379994693668) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 7379400274593406222360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512009) (lf 1004393985495842824) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1004413780866187334) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224996691971784716) (lf 3457359) (lf 6936777503711955402790) (lf 1224996691971784716)) (node (lf 1466419) (lf 9297996768450533867548) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1098955282677751820) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 765686706262540296) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 3539327) (lf 9002893911361545863218) (lf 14429905047)) (node (lf 35737953542169) (lf 1135017065582231604) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549285556453179416) (lf 122610311200804) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 8255332411) (lf 846753699786424332) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1204363) (lf 1157563659344281792) (lf 8707628896098669903892) (lf 1204363)) (node (lf 778263) (lf 16107462768) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 9298276015816687157320) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 120952655151160) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3522863) (lf 882803388063301668) (lf 2885804043)) (node (lf 58827831894059) (lf 7379517368183718068248) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772278987) (lf 1004423672310235144) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 1044957722653294666) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422773267) (lf 3277149) (lf 6936777505910978658346) (lf 3422773267)) (node (lf 1089973376418857106) (lf 1134992876326518812) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1089988771729391762) (lf 846758100181942292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389300) (lf 8560054936911655288840) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 84122707067016) (lf 819744752580083736) (lf 891820483057057848) (lf 84122707067016)) (node (lf 138001394393267) (lf 7379562420672666271798) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1004406082137194534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 6936741460621285212172) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 990873288056438804) (lf 10000343173)) (node (lf 1826959) (lf 7379481334988652527632) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 1117012562409111636) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 1004413780195098684) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946296333) (lf 3391803) (lf 134148203675684) (lf 1946296333)) (node (lf 7315218445) (lf 7896107267041817853976) (lf 7315218445) (lf 7315218445)) (node (lf 1613965) (lf 765688908842614796) (lf 1613965) (lf 1613965)) (node (lf 16040911055) (lf 1062970471157170268) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 3342701) (lf 7748479281151949111338) (lf 29139004497941)) (node (lf 64325255864357) (lf 109962840309806) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433477) (lf 1004423673115541524) (lf 7852433477) (lf 7852433477)) (node (lf 7986667575) (lf 8117414143935113560072) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 102265520603188) (lf 1098999263142838328) (lf 14698111123)) (node (lf 33539064504349) (lf 138550679928886) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 1098983323579875366) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719037) (lf 909804095509299212) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 8560181044298291658772) (lf 11208351879)) (node (lf 1335331) (lf 900799095949033488) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 909834883244310596) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239495) (lf 3260741) (lf 1044943972181000228) (lf 3154239495)) (node (lf 11745452175) (lf 138548666662936) (lf 11745452175) (lf 11745452175)) (node (lf 16040714443) (lf 909832137485139980) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 6936606350433440595976) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771907383428) (lf 3449251) (lf 882803388063350834) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 1080963973643681844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 105015977410596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 9003074032256896827400) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663780156267462668) (lf 1116994973108994106) (lf 9003074060844199149628) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 1044940128319766570) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 9002893890470824935436) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 548869) (lf 8658067577) (lf 1044916484390027284) (lf 548869)) (node (lf 8117414157133615939732) (lf 1335380) (lf 8707908158857985982556) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 113263120072776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3309863) (lf 93462246801444) (lf 13490004103)) (node (lf 12282290311) (lf 9297861658262689251352) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 74773166489608) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 990900776048754758) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 3227987) (lf 1062940778772758566) (lf 9731956873)) (node (lf 32439284424723) (lf 9150449837458353291292) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026216531) (lf 122605478903828) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 882780298319003656) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 734172510832263184) (lf 9003001997752602951730) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 119852807913524) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1794139) (lf 129749620351012) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 945832893064970252) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7231925398996240449556) (lf 1089541)) (node (lf 1319067) (lf 16912769148) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 1135020364117213262) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 129755190755384) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3326259) (lf 990889780730806308) (lf 9597722763)) (node (lf 129204361715851) (lf 8855256894083166552088) (lf 129204361715851) (lf 129204361715851)) (node (lf 15772246155) (lf 1062954524547579912) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 1098989367538212938) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 3195235) (lf 846770192461004842) (lf 10403094675)) (node (lf 31339638579221) (lf 136349911810076) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933445) (lf 1004410478975811604) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187076642734132) (lf 7231925392399170682888) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946378259) (lf 13087473688) (lf 1062957271447273528) (lf 1946378259)) (node (lf 138001260109995) (lf 8855301946572114755638) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 891817740720455718) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 8117333081340843999244) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 7231970434992514236436) (lf 13221666949)) (node (lf 2214830097) (lf 900799095143563280) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 16912449620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 990896933999181884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537246859) (lf 3522875) (lf 945859281344233508) (lf 10537246859)) (node (lf 7315365901) (lf 9298059816646293913624) (lf 7315365901) (lf 7315365901)) (node (lf 15906611397) (lf 76970042261516) (lf 15906611397) (lf 15906611397)) (node (lf 1974385) (lf 1099000919389798492) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 7305793452179133595690) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 11677630510) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 1062930883168428052) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 7748515319844572790844) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 864793388674187322) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 122606955462698) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664395965) (lf 1062926485121597452) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 8707809040083765051412) (lf 13356032135)) (node (lf 417827) (lf 981863889644453904) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 122609103093823) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1004418178778546244) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956871) (lf 3211591) (lf 990907372917112868) (lf 9731956871)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040714383) (lf 945832893937762316) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 7748263089678137262088) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838675991) (lf 3375485) (lf 1044932977064607794) (lf 5838675991)) (node (lf 135801968320663) (lf 102260219002932) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 666609714423037964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 981890282822516800) (lf 8117513256112264724548) (lf 121506572230805)) (node (lf 138551351550138) (lf 927847081992372288) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925349) (lf 1098971775352168490) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 8117513225325939146764) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 747678905762365460) (lf 77978150488493595035746308)) (node (lf 270363) (lf 136347495596067) (lf 270363) (lf 270363)) (node (lf 12953559201) (lf 1117002666804412488) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 107758515421240) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3244331) (lf 909820588183601188) (lf 13490004101)) (node (lf 1368201) (lf 900803493190074392) (lf 1368201) (lf 1368201)) (node (lf 58829979639883) (lf 1004410478170505224) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1044957722384859206) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 3211609) (lf 7748479278952925855782) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 109961632350236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102157552558725185994768402) (lf 1004396185324437524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 990866690986508296) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825475609) (lf 900809545336029200) (lf 882808885621522488) (lf 3825475609)) (node (lf 33539064487979) (lf 14630469684) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 134153237332004) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 1098955282677268492) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 8560090972305744085012) (lf 4630585349)) (node (lf 1826977) (lf 684626311687372816) (lf 1826977) (lf 1826977)) (node (lf 97926681115941660810297348) (lf 131955220676686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 134148203995192) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3408183) (lf 103358120001572) (lf 11476787339)) (node (lf 1053937981793255562) (lf 7379562404179991855128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810635) (lf 666609717040283660) (lf 1810635) (lf 1810635)) (node (lf 7584211023) (lf 1004423677276291154) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3342691) (lf 945849385739550762) (lf 14161207443)) (node (lf 64325524299827) (lf 11677368366) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 909832138022010900) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 882780298319167496) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107127827) (lf 837759151358033948) (lf 1098987168514752568) (lf 6107127827)) (node (lf 9224227824150619963546) (lf 9150485880549023481910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 945860936248999974) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 801717703244398604) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 8707709960891962720276) (lf 2617319431)) (node (lf 4362346513) (lf 819734302656217104) (lf 4362346513) (lf 4362346513)) (node (lf 127008023060679) (lf 119861129461846) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 1062954528037240892) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10537246853) (lf 3440961) (lf 1098981670956531748) (lf 10537246853)) (node (lf 1433647) (lf 10201235480) (lf 1433647) (lf 1433647)) (node (lf 1062970471896088716) (lf 860290892316508172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 1099005865245966440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840616371454885892) (lf 3539313) (lf 8560181056392919564330) (lf 83418980840616371454885892)) (node (lf 93091568025198314593222676) (lf 136351119769646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839151175) (lf 105014500835364) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 1080963977066709046) (lf 8560181066288524214332) (lf 33537050976269)) (node (lf 4362575901) (lf 9298059835337991585850) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 8117414146134136815628) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13745036271621) (lf 3408159) (lf 8707908119275567382548) (lf 13745036271621)) (node (lf 3557072901) (lf 117657408552976) (lf 3557072901) (lf 3557072901)) (node (lf 7047028805) (lf 630578720997998600) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 1044942872669577284) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3342663) (lf 1098999263142838308) (lf 13892706439)) (node (lf 1974447) (lf 10469408796) (lf 1974447) (lf 1974447)) (node (lf 1974479) (lf 1004423672578670604) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 9002641686692668473352) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893331) (lf 3473789) (lf 7305757427780161077298) (lf 10268893331)) (node (lf 1107989974220062870) (lf 105558753935412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120885321) (lf 111063492804644) (lf 8120885321) (lf 8120885321)) (node (lf 1153058410315284712) (lf 8117234002149041668108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223348365) (lf 109962102210632) (lf 8707908145663846449220) (lf 88521223348365)) (node (lf 138551351550108) (lf 12885590080) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925351) (lf 1004406082942500914) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 8707854071681992327180) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1335429) (lf 17249050817) (lf 765693304271880212) (lf 1335429)) (node (lf 221207) (lf 14631067738) (lf 221207) (lf 221207)) (node (lf 565315) (lf 119860189937736) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 111057050353720) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3359023) (lf 1062942977795899428) (lf 7379382255801213173892)) (node (lf 15570616456) (lf 1080947480969248792) (lf 15570616456) (lf 15570616456)) (node (lf 12175328513094792527882) (lf 909801897895477256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389501029) (lf 1004418179181199434) (lf 8389501029) (lf 8389501029))) (node (node (lf 1319057) (lf 3440987) (lf 8707854085975643488294) (lf 1319057)) (node (lf 133603213598867) (lf 981870486714220572) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605092909203) (lf 105013293023252) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 765686707202113544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520954912905) (lf 10939924496) (lf 990895278289027128) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 7084387493895012302902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 860285396503117862) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 6936723446222775697420) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 882786895388934164) (lf 2483200005)) (node (lf 1826971) (lf 83572547584016) (lf 1826971) (lf 1826971)) (node (lf 1026930679425286276) (lf 14362001492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 1004410481660166204) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 115454224302116) (lf 7453250302387237781643)) (node (lf 2885984269) (lf 8855301930079440338968) (lf 2885984269) (lf 2885984269)) (node (lf 13624713357) (lf 122604942032908) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 1062964968028889170) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 1098971775351849002) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 864786791604420654) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158293) (lf 945837291984273428) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105316) (lf 1098953083654176776) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537361547) (lf 10940022812) (lf 1062964968028782648) (lf 10537361547)) (node (lf 4362575931) (lf 1116992771199762486) (lf 4362575931) (lf 4362575931)) (node (lf 12839492372788973043740) (lf 1044940128051331110) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245757) (lf 9002812825677532119052) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9597689991) (lf 3178773) (lf 8117450179329202356244) (lf 9597689991)) (node (lf 10805780625) (lf 102264245534736) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489772093634) (lf 131956025983066) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 1099000917242314812) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1140973575) (lf 3547567) (lf 990899676335603748) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 9150548914451132366872) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339945998) (lf 1004410478438940684) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 5460866824533992112136) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 702645114753925252) (lf 3342709) (lf 8707908131370195288106) (lf 702645114753925252)) (node (lf 65424633258023) (lf 864791188308672564) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 105015306240036) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147497) (lf 9002956938666584981512) (lf 8121147497) (lf 8121147497))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 8707854098070271393852) (lf 85835946946058649289785356)) (node (lf 8389107765) (lf 1116994970223018042) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1004413778987139114) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 7305793435686459179020) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9740205138888510980100) (lf 3178789) (lf 801731996492808228) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 138548129792016) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 105012487553032) (lf 13490512069) (lf 13490512069)) (node (lf 8255266859) (lf 1098986074036666436) (lf 8255266859) (lf 8255266859))) (node (node (lf 18143082815497) (lf 3260747) (lf 765703199876530214) (lf 18143082815497)) (node (lf 1581201) (lf 9150404801462079504412) (lf 1581201) (lf 1581201)) (node (lf 16174932113) (lf 1062954524816015372) (lf 16174932113) (lf 16174932113)) (node (lf 7852679251) (lf 6936642379230459625480) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 3383707) (lf 8707709977384637136946) (lf 12282159251)) (node (lf 66524279136309) (lf 1135012667535654964) (lf 66524279136309) (lf 66524279136309)) (node (lf 5704851481) (lf 115455096930340) (lf 5704851481) (lf 5704851481)) (node (lf 140754200461544) (lf 747674506507878412) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 121506840682637) (lf 13422362691) (lf 9003002008747719229510) (lf 121506840682637)) (node (lf 516151) (lf 9150548936441364922432) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1004411580500721714) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 9003074034455920082956) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 90117) (lf 1958079) (lf 882786895388770324) (lf 90117)) (node (lf 121508719730829) (lf 117658683621460) (lf 8707854110164899299410) (lf 121508719730829)) (node (lf 1564847) (lf 9150666030031676768320) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1044940128856637490) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3326245) (lf 1062940778772611108) (lf 9731907719)) (node (lf 12282355879) (lf 702645110390882328) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147913) (lf 860280996443275272) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 945864779774967878) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224996691971784712) (lf 3490127) (lf 8707664934791293583398) (lf 1224996691971784712)) (node (lf 32439284441139) (lf 7379562406379015110684) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1099000914021089292) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 801715503818375176) (lf 16846332147) (lf 16846332147))) (node (node (lf 7896026202252887867526) (lf 89620667195420) (lf 8707755013380910923826) (lf 7896026202252887867526)) (node (lf 66524816023605) (lf 113255335444532) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248285167640) (lf 127556167467044) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8255135803) (lf 882782497342259212) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335435) (lf 3162371) (lf 9002776801278559600660) (lf 1335435)) (node (lf 516111) (lf 16107044931) (lf 516111) (lf 516111)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 122610311200824) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5033287691) (lf 3162419) (lf 891810587452260388) (lf 5033287691)) (node (lf 90068884532267569981440010) (lf 7600878297068635340824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197963) (lf 1044940126038065160) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 1062960575552520266) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570256915) (lf 3318163) (lf 8560090984400371990570) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 117658213859356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 1004406080929234964) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582258228) (lf 8707628889501600137224) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 87971199107208) (lf 837759151089598488) (lf 945863679390810168) (lf 87971199107208)) (node (lf 103916399583387) (lf 7600923349557583544374) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 882810541465698342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 7231889365801174908940) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 1044916484390191124) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 95667175669776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 1135026961187029076) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 945860937725395004) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3440955) (lf 882808885621522468) (lf 9887580933094851559428)) (node (lf 4093943821) (lf 109961363914776) (lf 4093943821) (lf 4093943821)) (node (lf 1941725) (lf 1004396184787566604) (lf 1941725) (lf 1941725)) (node (lf 16040911023) (lf 1062970465587028060) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3285391) (lf 8117414162626811232298) (lf 46731190542357)) (node (lf 64325255864341) (lf 9150485876150976970798) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704818709) (lf 1044916484390510612) (lf 5704818709) (lf 5704818709)) (node (lf 16712130803) (lf 8560136001704948105224) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 105564055535668) (lf 1062977062656868408) (lf 12550627467)) (node (lf 68723570860085) (lf 9150666024534118629430) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 1099000915765919782) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653501) (lf 945832893065134092) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 8707754996888236507156) (lf 13355835527)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1004413780731969604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723143) (lf 3293509) (lf 1062958370958917668) (lf 5301723143)) (node (lf 16040452267) (lf 9150666008041444212760) (lf 16040452267) (lf 16040452267)) (node (lf 13893197967) (lf 909804096918732812) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 7231754255613330292744) (lf 1974511) (lf 1974511))) (node (node (lf 85772108734596) (lf 3539321) (lf 891810587452309554) (lf 85772108734596)) (node (lf 100617327796375) (lf 1116992771199516724) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 122608163455012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034793) (lf 666609713080860684) (lf 8658034793) (lf 8658034793))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 8560181070686570725444) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 109964048269376) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1044957720505810986) (lf 942187) (lf 942187)) (node (lf 974959) (lf 8560181039900245147660) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658067569) (lf 1062930883167944724) (lf 90119)) (node (lf 8117414157133615939724) (lf 688195) (lf 9003056064037875679324) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 963880277192114248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3326247) (lf 846770192460890148) (lf 9731907717)) (node (lf 15503646887) (lf 95667712540696) (lf 15503646887) (lf 15503646887)) (node (lf 15638012041) (lf 122604673761288) (lf 15638012041) (lf 15638012041)) (node (lf 16846250155) (lf 1004423676470984774) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187983) (lf 3277139) (lf 1098969576328593446) (lf 1187983)) (node (lf 63225878470707) (lf 9298023790048298139676) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 860278798225293332) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 891787497707962376) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893641) (lf 819744752043212816) (lf 8707908135768241799218) (lf 1677893641)) (node (lf 11511308765289750364184) (lf 688180) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398278219) (lf 129755190755364) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 990868890009763852) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3260675) (lf 7305712375291212873748) (lf 872488965)) (node (lf 1319063) (lf 1117024659922944112) (lf 1319063) (lf 1319063)) (node (lf 11953940565910847266882) (lf 8043744299713359953998) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 129749620613176) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3375413) (lf 1044932977064558628) (lf 10403029131)) (node (lf 129205167022219) (lf 9150404799263056248856) (lf 129205167022219) (lf 129205167022219)) (node (lf 129207314800843) (lf 1062924286098661384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 1099000918181838922) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 3228003) (lf 882798990016839722) (lf 12013707411)) (node (lf 64325255864371) (lf 138548935098396) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433491) (lf 891817739512496148) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 7305712368694143107080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378251) (lf 1134996726496591896) (lf 1098986069003108408) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 9150449851752004452406) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 1004411579695415334) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 8560054939110678544396) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1105927) (lf 3195149) (lf 7305757411287486660628) (lf 1105927)) (node (lf 4362346525) (lf 79170474770448) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1117024657037197396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 990895278490615868) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321394720901) (lf 3350935) (lf 990895278289027108) (lf 86321394720901)) (node (lf 1351139265865924644) (lf 113259898847256) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 14832672909) (lf 105012756152332) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946281) (lf 1062977068226936936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980732527781374738436) (lf 3457393) (lf 8560172049193664806954) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 1116988373153251374) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 1062972117538930708) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 7748515291257270468616) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 864791194952532022) (lf 8560172059089269456956) (lf 1286173)) (node (lf 4362575925) (lf 105565599039546) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 860290894329774122) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 1098955282677432332) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 9002956945263654748180) (lf 7305658333200028598407)) (node (lf 1368227) (lf 9664364560) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 122610311200831) (lf 7047028807) (lf 7047028807)) (node (lf 16712081641) (lf 990899682979577924) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222795) (lf 3227975) (lf 1062964968028782628) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 837755296490618908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 1004418175020449804) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 8117197971152999383048) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838659603) (lf 3391869) (lf 1062947375842525234) (lf 5838659603)) (node (lf 855784546461073558) (lf 12482723892) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5839167561) (lf 108864469516324) (lf 5839167561) (lf 5839167561)) (node (lf 136905775554793) (lf 6936642381429482881036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186381) (lf 12886237248) (lf 8707809066472044118084) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 113262583201856) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 105015306289202) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 8560235083095773691916) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1106053) (lf 8657969217) (lf 6936723450620822208532) (lf 1106053)) (node (lf 270359) (lf 138549404860500) (lf 270359) (lf 270359)) (node (lf 17248559293) (lf 1135017065582329928) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 122608700391480) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 3309867) (lf 945849385739436068) (lf 10268844169)) (node (lf 1908903) (lf 83568521281560) (lf 1908903) (lf 1908903)) (node (lf 50033081278475) (lf 891817738707189768) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194667) (lf 1062958370959122502) (lf 7584194667) (lf 7584194667))) (node (node (lf 10805715085) (lf 3277145) (lf 8707709970787567370278) (lf 10805715085)) (node (lf 102816619585683) (lf 9298059818845317169180) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 860285395295158292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 1044909887320260616) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 89619862028304) (lf 891816085010481208) (lf 3825410057)) (node (lf 32439015923739) (lf 16107044916) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 134148203995172) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 6272640659568023879692) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8707664924895688933396) (lf 1409392645)) (node (lf 1269911) (lf 6715299469142098378768) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 136353267253326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 134155384815672) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3424567) (lf 107756703383588) (lf 13624270987)) (node (lf 1053944578863022218) (lf 7600923333064909127704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1941707) (lf 1004384090159480844) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 1044950569250971730) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3178857) (lf 990885382684344362) (lf 12013756563)) (node (lf 29140480991253) (lf 819750795330633774) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 909808494965243924) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105330) (lf 891787497708126216) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3959644171) (lf 864780749122306076) (lf 1044946171204288568) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 113261912113206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 1004418176765280294) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 6936777489418304241676) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 9002857866071852417044) (lf 4764803079)) (node (lf 10805813401) (lf 100065222246416) (lf 10805813401) (lf 10805813401)) (node (lf 118210990497927) (lf 131955757547606) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044900) (lf 1062972120223285308) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 702640716170477700) (lf 3473729) (lf 891820483057057828) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1116976278525345816) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 846753702135431180) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 1099005867393450088) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980840616371656237060) (lf 3178869) (lf 8707755008982864412714) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 7986667603) (lf 122606686879780) (lf 7986667603) (lf 7986667603)) (node (lf 16577650871) (lf 8560181037701221892104) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 1116992774085738550) (lf 8707773033276978577468) (lf 51129237020685)) (node (lf 8389140541) (lf 113262180548666) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 891806191083634730) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 8560136003903971360780) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40133315338245) (lf 3473695) (lf 9003056024455457079316) (lf 40133315338245)) (node (lf 10773348927598900822020) (lf 119856431841296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899512329) (lf 1004379691844468744) (lf 4899512329) (lf 4899512329)) (node (lf 7315742795) (lf 1044957722250641476) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3162443) (lf 1062977062656868388) (lf 13892968591)) (node (lf 12953444497) (lf 1080949679992504348) (lf 12953444497) (lf 12953444497)) (node (lf 1695889) (lf 1044940126306500620) (lf 1695889) (lf 1695889)) (node (lf 1974505) (lf 666607514057605128) (lf 1974505) (lf 1974505))) (node (node (lf 10268893319) (lf 3506557) (lf 7748479285549995622450) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 12885426228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 111057050353700) (lf 5839069209) (lf 5839069209)) (node (lf 140754200477940) (lf 8559955859918876213260) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 103914654638229) (lf 963880284506996808) (lf 9003056050843736145988) (lf 103914654638229)) (node (lf 1564735) (lf 1116998268757901376) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 9003001976861882023948) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 6936741465019331723284) (lf 1138823)) (node (lf 221199) (lf 1117012565295038554) (lf 221199) (lf 221199)) (node (lf 581699) (lf 131954818023496) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 122609103093816) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3408175) (lf 1098971775351734308) (lf 1138699)) (node (lf 1400875) (lf 1116976278525083672) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 1004413776705437704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 990902975072010314) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1204243) (lf 3539291) (lf 8707908129171172032550) (lf 1204243)) (node (lf 837769598262853778) (lf 10469670940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605361344659) (lf 81370236256276) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305913909) (lf 6936741458422261956616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720660063086346376) (lf 1080953530431176720) (lf 1044938474622779448) (lf 720660063086346376)) (node (lf 94905178124558541550600218) (lf 837769591886659638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 1004400584578973734) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 7305658327697637818380) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 891794094777892884) (lf 4630683653)) (node (lf 1237135) (lf 9150269686876188377104) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1117010363385823316) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 891816086688284732) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3277113) (lf 120952453529636) (lf 1155085)) (node (lf 7315218469) (lf 9150449835259330035736) (lf 7315218469) (lf 7315218469)) (node (lf 15906463885) (lf 747674510333100044) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 1062972121699680338) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3178861) (lf 7231970447087142141994) (lf 1220629)) (node (lf 33538930286613) (lf 105564793733166) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820741) (lf 1004418175557320724) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 7231970428395444469768) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 1080953531236483100) (lf 1098993765584617528) (lf 12550643867)) (node (lf 35738222026781) (lf 119858981978166) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567320846287716380) (lf 1044926379995160614) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067180221) (lf 846753699786588172) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 8560172037099036901396) (lf 10134560903)) (node (lf 12953329817) (lf 864770298930003984) (lf 12953329817) (lf 12953329817)) (node (lf 7896134315035445444742) (lf 136354072559706) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 891820491177246788) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154255887) (lf 3178821) (lf 1044942872669356068) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 119856968712216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339913230) (lf 891817738975625228) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107241) (lf 630578717038575624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702645114753925252) (lf 3252619) (lf 9003056036550084984874) (lf 702645114753925252)) (node (lf 65424633159703) (lf 900819985864507444) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 122607492284452) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 8707854069482969071624) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127537679366701088780) (lf 102265520816186) (lf 9003002003250161090620) (lf 85837127537679366701088780)) (node (lf 68723570810909) (lf 117660227125306) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 1004418177033715754) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 7748515293456293724172) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9740205143286557491204) (lf 3195173) (lf 91263223513124) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 702645108243398680) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 74773166325768) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 1098986069003329604) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035172900632860393480) (lf 3293515) (lf 6936741474914936373286) (lf 10035172900632860393480)) (node (lf 1974465) (lf 7084387479601361141788) (lf 1974465) (lf 1974465)) (node (lf 1974473) (lf 1062926485121916940) (lf 1974473) (lf 1974473)) (node (lf 7852679219) (lf 7231790284410349322248) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 3408255) (lf 9002857882564526833714) (lf 14429642899)) (node (lf 35737953558553) (lf 109956800512052) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120868889) (lf 122609640030244) (lf 8120868889) (lf 8120868889)) (node (lf 2056315) (lf 765688905285795852) (lf 2056315) (lf 2056315))) (node (node (lf 121508719763613) (lf 13423370312) (lf 8707908146763358076998) (lf 121508719763613)) (node (lf 516143) (lf 119859653066816) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 765693303332306964) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 155653) (lf 1827007) (lf 945837291111481364) (lf 155653)) (node (lf 6936696433977169445004) (lf 117660831105108) (lf 9003002015344788996178) (lf 6936696433977169445004)) (node (lf 1581121) (lf 9298276011418640646208) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1044957721042681906) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778631) (lf 3162407) (lf 1098969576328445988) (lf 10268778631)) (node (lf 11745419399) (lf 85772107743256) (lf 11745419399) (lf 11745419399)) (node (lf 15638012101) (lf 860285394489851912) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 1004418178912763974) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224996691971768328) (lf 3539279) (lf 9002812839971183280166) (lf 1224996691971768328)) (node (lf 63225610018867) (lf 864776895999770652) (lf 63225610018867) (lf 63225610018867)) (node (lf 47834460741651) (lf 105013292859412) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 74770549080072) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 1335363) (lf 9002902918560800620594) (lf 1253401)) (node (lf 66524279119897) (lf 13825065012) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900401952093700120) (lf 127550328922148) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 16980599027) (lf 891789696731217932) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3187075) (lf 801722101290909716) (lf 1335443)) (node (lf 778255) (lf 16644333688) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 981897974504915022) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 127556167467064) (lf 1892455) (lf 1892455))) (node (node (lf 5033385995) (lf 3195187) (lf 909824986230177828) (lf 5033385995)) (node (lf 102816082649227) (lf 819738700702728216) (lf 102816082649227) (lf 102816082649227)) (node (lf 15772377291) (lf 1044909887320743944) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 1062960569982378058) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570453523) (lf 3514795) (lf 8707664936990316838954) (lf 5570453523)) (node (lf 33538930286643) (lf 119857237147676) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 801715504221143048) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 87971199090824) (lf 864780748853870616) (lf 990899676335603768) (lf 87971199090824)) (node (lf 138001394393259) (lf 864791189650931766) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 882796792805621798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 7305676342096147333132) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 1062930883168108564) (lf 10000375941)) (node (lf 1318945) (lf 819734300642934800) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 16107044948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 945859282216828988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3473723) (lf 891816085010481188) (lf 86321394720907)) (node (lf 7315365925) (lf 8855337958876459368472) (lf 7315365925) (lf 7315365925)) (node (lf 1810573) (lf 860285394758287372) (lf 1810573) (lf 1810573)) (node (lf 16040714415) (lf 1062972122370768988) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801155093) (lf 3375473) (lf 8560136020396645777450) (lf 46732801155093)) (node (lf 33538661720085) (lf 113261375242286) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852433429) (lf 1044957719029415956) (lf 7852433429) (lf 7852433429)) (node (lf 16712130791) (lf 8707709954294892953608) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 1335348) (lf 1099008059235991608) (lf 14698111115)) (node (lf 4094124061) (lf 9298276005921082507318) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766813) (lf 860285396771553322) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 990868890009927692) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 8560199058696801173524) (lf 11208417415)) (node (lf 319523) (lf 9150485859658302554128) (lf 319523) (lf 319523)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 945863686705791044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301985295) (lf 3342661) (lf 1044946171204288548) (lf 5301985295)) (node (lf 11745419407) (lf 9298275989428408090648) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 1004413776973873164) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 7305541231908302716936) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 3187075) (lf 945853783786061874) (lf 1237015)) (node (lf 135801968418983) (lf 864793387331960884) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 107764957872164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034745) (lf 6272559594774731063308) (lf 8658034745) (lf 8658034745))) (node (node (lf 86322065875085) (lf 900825489529700416) (lf 8707755023276515573828) (lf 86322065875085)) (node (lf 139101174472861) (lf 9150485886046581620800) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1062954526829281322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 8707754992490189996044) (lf 909407) (lf 909407))))) (node (node (node (node (lf 155655) (lf 8658067521) (lf 1098959680723779604) (lf 155655)) (node (lf 8117414155484147122316) (lf 1597524) (lf 9003074078436385194076) (lf 8117414155484147122316)) (node (lf 11806492703664705601568) (lf 13422461000) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 105015977410616) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 3162411) (lf 882798990016725028) (lf 10268778629)) (node (lf 15503515783) (lf 819738698689445912) (lf 15503515783) (lf 15503515783)) (node (lf 1044945627757707400) (lf 882810539452432392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 1044943978019749958) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 3359063) (lf 7231970444888118886438) (lf 88520417976457)) (node (lf 92484965266054652776169490) (lf 7600959364060951412764) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 63228026183699) (lf 1004393986301149204) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 909801896485879816) (lf 16846315731) (lf 16846315731))) (node (node (lf 3825410069) (lf 837759150552727568) (lf 9003056040948131495986) (lf 3825410069)) (node (lf 11511308769138242404376) (lf 131948912214068) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 51133398278171) (lf 129749620613156) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1044912086343516172) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7748434233061047418900) (lf 1409359877)) (node (lf 1319055) (lf 1135043456478969976) (lf 1319055) (lf 1319055)) (node (lf 11953868501719538221060) (lf 117661569302606) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449927719) (lf 129757338239032) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3424565) (lf 1062947375842476068) (lf 11476770955)) (node (lf 837765199679471754) (lf 9297978751853001097240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 1098953083654496264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 990907379560972370) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3260771) (lf 891806189405798442) (lf 14161191059)) (node (lf 33538661834789) (lf 819750793317351470) (lf 33538661834789) (lf 33538661834789)) (node (lf 5704933397) (lf 891794096455729172) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 9002812823478508863496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959660571) (lf 89620667072540) (lf 1044943972181000248) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 9298023804341949300790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 909818390569893926) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 8707628891700623392780) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 7453331363877431509012) (lf 1006706695)) (node (lf 2214797329) (lf 9664102416) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 1135039055815114836) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 1004423675799896124) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940485) (lf 3375425) (lf 1044938474622779428) (lf 9731940485)) (node (lf 1351139265865924620) (lf 9150512885654113337368) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15906414733) (lf 76972189745164) (lf 15906414733) (lf 15906414733)) (node (lf 70926084186217) (lf 1062977062656868447) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980840616371656237074) (lf 3482023) (lf 8707746001783609655338) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1098983322371915796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8560172030501967134728) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237069845) (lf 900819991971561526) (lf 8707746011679214305340) (lf 51129237069845)) (node (lf 35738221977629) (lf 900822185693216826) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 882810541734133802) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 7231970430594467725324) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122313) (lf 3522845) (lf 8707854076080038838292) (lf 1122313)) (node (lf 1400995) (lf 1116971880478834704) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 127558314950719) (lf 4899528713) (lf 4899528713)) (node (lf 16712016073) (lf 990899676537126980) (lf 16712016073) (lf 16712016073))) (node (node (lf 13892706443) (lf 3260743) (lf 1098993765584617508) (lf 13892706443)) (node (lf 1581231) (lf 864776894657495068) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 990896930777956364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 8559919828922833928200) (lf 1974509) (lf 1974509))) (node (node (lf 5838659591) (lf 3416479) (lf 1098976173398360114) (lf 5838659591)) (node (lf 1107989974220161190) (lf 1135009369000722484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120885333) (lf 108858027065380) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 7231790286609372577804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230797) (lf 1080969474624847936) (lf 9002956971651933814852) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 9150512907644345892928) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 122607492333618) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 9002956940865608237068) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 9002758786880050085908) (lf 1138821)) (node (lf 270351) (lf 14362632278) (lf 270351) (lf 270351)) (node (lf 17248559265) (lf 8043744296414825070664) (lf 17248559265) (lf 17248559265)) (node (lf 6778560549) (lf 108858027065400) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490069641) (lf 3391789) (lf 990885382684229668) (lf 13490069641)) (node (lf 15637733513) (lf 963853888912785432) (lf 15637733513) (lf 15637733513)) (node (lf 12175328519692063694914) (lf 891787499385962504) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194661) (lf 1062972120894373958) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 3293529) (lf 9002857875967457067046) (lf 1187981)) (node (lf 133603213631667) (lf 927827290783072284) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 1004400583371014164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415221) (lf 1062924286098178056) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84626873552489231146975240) (lf 963859940119330832) (lf 909830483788398648) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 16643981364) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 134155384815652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 6567788564747913576460) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 9002812830075578630164) (lf 2483134469)) (node (lf 1269903) (lf 7084234350616960499728) (lf 1269903) (lf 1269903)) (node (lf 15369576645) (lf 138552290541646) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 882810542942093372) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3473719) (lf 108856349229092) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 864774696976515096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663117) (lf 105012755988492) (lf 1663117) (lf 1663117)) (node (lf 7449960495) (lf 1044957723190165586) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161240211) (lf 3211625) (lf 1044928579018096682) (lf 14161240211)) (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 1004413777510744084) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498596) (lf 990866690986672136) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 6107389979) (lf 927831143905607708) (lf 1062960569982206008) (lf 6107389979)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 1567320846287716436) (lf 990896932522786854) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067245805) (lf 7231925394598193938444) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617368583) (lf 3490065) (lf 7305793440084505690132) (lf 2617368583)) (node (lf 10805813393) (lf 9150404794865009737744) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 136353804124246) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 1098983325056270396) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3506497) (lf 909834881834975268) (lf 1171471)) (node (lf 61026049810471) (lf 1134990677303263256) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 882810539720867852) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 1099008059235991647) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321931657363) (lf 3277173) (lf 8560199070791429079082) (lf 86321931657363)) (node (lf 31339772796967) (lf 9298239972726016966702) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 105014769303588) (lf 5839151127) (lf 5839151127)) (node (lf 9150697582724241866934) (lf 8707754990291166740488) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 1135007172595253302) (lf 8707809062073997606972) (lf 51131384569877)) (node (lf 68723839311901) (lf 981886979388637242) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1004411579963850794) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 8707709956493916209164) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40133852274697) (lf 3490079) (lf 9003074038853966594068) (lf 40133852274697)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 666607518017028104) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3195211) (lf 1099005860212703268) (lf 7600842263877932630150)) (node (lf 16174817455) (lf 1134992876326256668) (lf 16174817455) (lf 16174817455)) (node (lf 16174932169) (lf 1044912086343999500) (lf 16174932169) (lf 16174932169)) (node (lf 2105585) (lf 6272559592575707807752) (lf 2105585) (lf 2105585))) (node (node (lf 12282175639) (lf 3539325) (lf 8117414167024857743410) (lf 12282175639)) (node (lf 35737953558581) (lf 1080969471201902644) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885273) (lf 122609103093796) (lf 8120885273) (lf 8120885273)) (node (lf 136905708437736) (lf 8707529812508821061644) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 121506840682645) (lf 13422362659) (lf 9003074065242245660740) (lf 121506840682645)) (node (lf 532543) (lf 1135012667535818816) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 882803389875388466) (lf 1892515) (lf 1892515)) (node (lf 2056431) (lf 8707908114877520871436) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204359) (lf 17249018049) (lf 8117333085738890510356) (lf 1204359)) (node (lf 778267) (lf 1135026963804553306) (lf 778267) (lf 778267)) (node (lf 614467) (lf 136352864600136) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 115455096930360) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3457327) (lf 97860293378084) (lf 2885787659)) (node (lf 3959808043) (lf 1134990677303001112) (lf 3959808043) (lf 3959808043)) (node (lf 99740291233317385788735498) (lf 945830694914506760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 1004423676739420234) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 3178845) (lf 9003074048749571244070) (lf 3422724115)) (node (lf 1089973376620322978) (lf 1080949679992766492) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1089990970954113218) (lf 122605479067668) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 7231889363602151653384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720660063086346376) (lf 1116982327450206224) (lf 1062952873400696888) (lf 720660063086346376)) (node (lf 103916399648939) (lf 102266795671606) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 105014500982822) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 8707610877302113878028) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 909808493555810324) (lf 4630814725)) (node (lf 1564823) (lf 702640712344371216) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 14630469716) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1004411581171810364) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957195) (lf 3326265) (lf 127550328602660) (lf 1140957195)) (node (lf 4093992973) (lf 9298023787849274884120) (lf 4093992973) (lf 4093992973)) (node (lf 1810629) (lf 1004393985764278284) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823))) (node (node (lf 29138736029715) (lf 3244397) (lf 7305757423382114566186) (lf 29138736029715)) (node (lf 64325524332597) (lf 7600959373956556062766) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499029) (lf 990896931314827284) (lf 7852499029) (lf 7852499029)) (node (lf 8121147479) (lf 7305757404690416893960) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 1044956066809086008) (lf 14698127515)) (node (lf 68723839311931) (lf 131953610063926) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788973043740) (lf 1044957720237375526) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 882782497342423052) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 8707745989688981749780) (lf 11208302727)) (node (lf 12953329809) (lf 105562780467216) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 138553095848026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 891820484734795844) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301739535) (lf 3195205) (lf 1062957271447273508) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 131951596797976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644899552838074382) (lf 891789698409218060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194349) (lf 6272523563778688778248) (lf 16175194349) (lf 16175194349))) (node (node (lf 85772108734610) (lf 3375481) (lf 9003074050948594499626) (lf 85772108734610)) (node (lf 93694038668630720082395158) (lf 100061195714612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 12818251812) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131113) (lf 8707908112678497615880) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736280084) (lf 12483584058) (lf 8707908141265799938108) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 9150566947541339553850) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 990896932791222314) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 8560172032700990390284) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9740205143287027277830) (lf 3227941) (lf 846767993437601828) (lf 9740205143287027277830)) (node (lf 10847144912193109418018) (lf 6715317487938654404632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 110514274869385) (lf 122604673597448) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1099000917779185732) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035172900632860393480) (lf 3342667) (lf 8707628905994274553894) (lf 10035172900632860393480)) (node (lf 1974417) (lf 7379535384781250838556) (lf 1974417) (lf 1974417)) (node (lf 1646737) (lf 1062972117002059788) (lf 1646737) (lf 1646737)) (node (lf 8255332403) (lf 8707529810309797806088) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159239) (lf 3473791) (lf 7305793456577180106802) (lf 12282159239)) (node (lf 66524816023607) (lf 13422362676) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120770585) (lf 120959097602084) (lf 8120770585) (lf 8120770585)) (node (lf 8389615707) (lf 801717702841630732) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 1080973872671359048) (lf 9003074066341757288518) (lf 103914386137229)) (node (lf 1581247) (lf 131954281152576) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 1004413779524010034) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 801722100888141844) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 286725) (lf 9445859000902036996286) (lf 990873288056274964) (lf 286725)) (node (lf 8117288054694580748428) (lf 688163) (lf 9003074072938827055186) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 927851480038883400) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 1062954527366152242) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3211559) (lf 801734195516096548) (lf 110511187370119)) (node (lf 15503581351) (lf 9150287705672744402968) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 105012487716872) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 990900782491205702) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 3162451) (lf 846767993437749286) (lf 9731956877)) (node (lf 32439150206995) (lf 105563585773596) (lf 32439150206995) (lf 32439150206995)) (node (lf 63228026200147) (lf 81370236092436) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 846751500763168776) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 734170311808974864) (lf 8560199075189475590194) (lf 13745439023113)) (node (lf 66524816023577) (lf 117653516222516) (lf 66524816023577) (lf 66524816023577)) (node (lf 1549304248285069336) (lf 127558314950692) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 16980599019) (lf 909804095509135372) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 6936777493816350752788) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 16644595832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 13825114190) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 127558314950712) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3227955) (lf 945853783786012708) (lf 5033517067)) (node (lf 129205167055019) (lf 100065759117336) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698504331) (lf 1044957718224109576) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 1062972121162809418) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 3162467) (lf 9002812842170206535722) (lf 10134659219)) (node (lf 31339638579237) (lf 131951865233436) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820755) (lf 882786897200971796) (lf 6241820755) (lf 6241820755)) (node (lf 112434676543674628493180980) (lf 6936777487219280986120) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269787) (lf 10939990040) (lf 1044942872669356088) (lf 1269787)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 1004410480183771174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 7748398199865981878284) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 1098959680723943444) (lf 13221601413)) (node (lf 2214830105) (lf 864770297587728400) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 16643981396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1004418178241675324) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 3506491) (lf 909830483788398628) (lf 9731940491)) (node (lf 7315169293) (lf 9150485864056349065240) (lf 7315169293) (lf 7315169293)) (node (lf 1941645) (lf 801717705861644300) (lf 1941645) (lf 1941645)) (node (lf 8855513644349823500462) (lf 1098999263142862940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 3408241) (lf 8707709972986590625834) (lf 46732801187861)) (node (lf 64325524299813) (lf 981880382318870574) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 1062954525352886292) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 9002857859474782650376) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 138549404860468) (lf 7305793462074738245692) (lf 14698373275)) (node (lf 8389107771) (lf 7379562422871689527354) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 105014769418282) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 1044912086343680012) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 8117513229723985657876) (lf 13355901063)) (node (lf 352291) (lf 113259361976336) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 107764958093380) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 945863680263340100) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731956875) (lf 3162439) (lf 1062960569982205988) (lf 9731956875)) (node (lf 16040452263) (lf 7379481341585722294300) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 945860934504169484) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 7453115184498247565320) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691192343) (lf 3219847) (lf 990889780730855474) (lf 3691192343)) (node (lf 135801968418967) (lf 900822184887795764) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 107758515421220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 6567707499954620760076) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914386186389) (lf 927847087293972544) (lf 9002902928456405270596) (lf 103914386186389)) (node (lf 105565801365660) (lf 9298059838636526469184) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892581) (lf 1062972119015325738) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 8560199054298754662412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155659) (lf 8658034801) (lf 6567788569145960087572) (lf 155659)) (node (lf 8117414157133615890572) (lf 131952334995540) (lf 9003074085033454960744) (lf 8117414157133615890572)) (node (lf 11806492703664705568800) (lf 1080973869248577608) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 122608163455032) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3195179) (lf 891806189405683748) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 864774695634239512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1044943972181205062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3178841) (lf 7305757421183091310630) (lf 9731940489)) (node (lf 92487031301390908245950482) (lf 900805693018800156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 860280997248581652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 945830694041714696) (lf 16846315699) (lf 16846315699))) (node (node (lf 2214797321) (lf 864780748316999696) (lf 9003074055346641010738) (lf 2214797321)) (node (lf 1531963) (lf 14362001460) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 129757338239012) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 1062926485121433612) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 8117369114535909539860) (lf 2483101701)) (node (lf 1564833) (lf 5756068777307456864272) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 119860592590926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 134153237332024) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3359031) (lf 1098976173398310948) (lf 13624254603)) (node (lf 1053944579064422562) (lf 102264782405656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1663173) (lf 860268902083624972) (lf 1663173) (lf 1663173)) (node (lf 7584211051) (lf 990907373118521426) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 3309923) (lf 909820588183715882) (lf 12013723795)) (node (lf 33538661834773) (lf 95663149187118) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995625029) (lf 1004411578487455764) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 846751500763332616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 1062958370958917688) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 900819986669961270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 1004413778718703654) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 9002776796880513089548) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 8560136008302017871892) (lf 1543577607)) (node (lf 4362346521) (lf 7084369458605781860368) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 1135043453861691476) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 1044957721713770556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537279629) (lf 3408193) (lf 1062952873400696868) (lf 10537279629)) (node (lf 1351139265865875468) (lf 963853888913047576) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 15906611341) (lf 122604942196748) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 1062977070374420584) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840614172431630340) (lf 3506545) (lf 9002893906963499352106) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8707745983091911983112) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521685) (lf 12215148598) (lf 9002893916859104002108) (lf 51129505521685)) (node (lf 68723839311925) (lf 109963645616186) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 882798991828877354) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 7305757406889440149516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40133315338247) (lf 3359007) (lf 9003001981259928535060) (lf 40133315338247)) (node (lf 1466531) (lf 1134986279256752144) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 860264503768612872) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 1004423676336767044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745222791) (lf 3293511) (lf 1062970465587003428) (lf 11745222791)) (node (lf 1433745) (lf 900805692213329948) (lf 1433745) (lf 1433745)) (node (lf 1695945) (lf 990868890211549196) (lf 1695945) (lf 1695945)) (node (lf 17248952553) (lf 8707493781512778776584) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838921751) (lf 3441021) (lf 7231970451485188653106) (lf 5838921751)) (node (lf 1107989974220161174) (lf 900825483422728244) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5839167513) (lf 122608834625572) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284712) (lf 7748299120674179547148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730843) (lf 1135012670153392192) (lf 9003002007648207601732) (lf 121508719730843)) (node (lf 138551150198940) (lf 981890277923520576) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876131) (lf 860290894866645042) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 8560280119092047478796) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204357) (lf 17249050865) (lf 6567806583544469602324) (lf 1204357)) (node (lf 778273) (lf 14362894422) (lf 778273) (lf 778273)) (node (lf 1153027620231151776) (lf 117661166649416) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906709733) (lf 122608834625592) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490135177) (lf 3457325) (lf 1044928579017981988) (lf 13490135177)) (node (lf 1908873) (lf 10200973336) (lf 1908873) (lf 1908873)) (node (lf 12175256455500754599946) (lf 1004411577682149384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389533805) (lf 1099000917913403462) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187977) (lf 3342681) (lf 8560199068592405823526) (lf 1187977)) (node (lf 133602945163411) (lf 113260167282716) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438020456222074355730) (lf 81368088772628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 1098953083654012936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84122774184073) (lf 981874338628845584) (lf 945859281344233528) (lf 84122774184073)) (node (lf 94905178124558541550665770) (lf 16912449588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 1004396186532397094) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 747674507715854348) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 846758097833099284) (lf 4630618117)) (node (lf 1564827) (lf 684626313834856464) (lf 1564827) (lf 1564827)) (node (lf 13490495621) (lf 981902372551442516) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 882808887433527356) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3522871) (lf 111055640920100) (lf 13624500363)) (node (lf 4093992997) (lf 105563317338136) (lf 4093992997) (lf 4093992997)) (node (lf 15906463941) (lf 76972189581324) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 1062964973599031378) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3228009) (lf 1062942977796014122) (lf 14161436819)) (node (lf 64324987412501) (lf 102266258800686) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 945860935041040404) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 1062924286098341896) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361555) (lf 89620667334684) (lf 990907372917112888) (lf 10537361555)) (node (lf 35738222026805) (lf 12214501430) (lf 35738222026805) (lf 35738222026805)) (node (lf 1567303803656110108) (lf 1004423674323501094) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067245789) (lf 8560090967907697573900) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 7748515297854340235284) (lf 4765048839)) (node (lf 12953329821) (lf 7379535378184181071888) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 138552827412566) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004680) (lf 1098981670956818492) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140973579) (lf 3522881) (lf 945863679390810148) (lf 1140973579)) (node (lf 11142112669538808283150) (lf 117657945423896) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322848423038629232654) (lf 882782499154460684) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723048) (lf 1099008066416705644) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321931657349) (lf 3309941) (lf 8707854088174666743850) (lf 86321931657349)) (node (lf 30239992635415) (lf 837769590141796404) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 122606955348004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2039929) (lf 9002902895471056437256) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 864793393975787578) (lf 8560280145480326545468) (lf 51131384569869)) (node (lf 4094074909) (lf 12482936890) (lf 4094074909) (lf 4094074909)) (node (lf 1827023) (lf 909820589593149482) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 9002857861673805905932) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9739988966106397196292) (lf 3522847) (lf 765703198936973348) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 136349106503696) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028745) (lf 1004384089891045384) (lf 7047028745) (lf 7047028745)) (node (lf 7449960491) (lf 1062957271447494724) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3244363) (lf 1099008059235991588) (lf 1187857)) (node (lf 16174669969) (lf 7084369465202851627036) (lf 16174669969) (lf 16174669969)) (node (lf 13893181585) (lf 1044957718492545036) (lf 13893181585) (lf 13893181585)) (node (lf 1990771) (lf 666607515399782408) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 3359103) (lf 8560136024794692288562) (lf 14429659287)) (node (lf 31339772813337) (lf 1116998268757737524) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120868937) (lf 115461539381284) (lf 8120868937) (lf 8120868937)) (node (lf 140754200477928) (lf 9002677717688710758412) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 103914654638221) (lf 13423108168) (lf 8707854103567829532742) (lf 103914654638221)) (node (lf 516155) (lf 117660629778496) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 891810589130145842) (lf 1990891) (lf 1990891)) (node (lf 2056415) (lf 9003056020057410568204) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335431) (lf 17248952513) (lf 8560054943508725055508) (lf 1335431)) (node (lf 188431) (lf 16107044899) (lf 188431) (lf 188431)) (node (lf 680003) (lf 138551887888456) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 122609640030264) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3506479) (lf 846774590507466788) (lf 5033271307)) (node (lf 32438747488267) (lf 7084369463003828371480) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698537163) (lf 1004418174752014344) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 1044946171204460618) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 3244381) (lf 801734195918815274) (lf 5570207763)) (node (lf 1089971177395601554) (lf 1116978477548601372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 981902380672499858) (lf 860290892853379092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 7305676339897124077576) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87971199107220) (lf 1134996725959720976) (lf 1098981670956531768) (lf 87971199107220)) (node (lf 103916399648923) (lf 9297996782744185028662) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 122606687027238) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492573) (lf 765688906225369100) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 945837291111645204) (lf 9463472261)) (node (lf 1826967) (lf 85771570872336) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 1080983764853276756) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 909830485197799484) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957189) (lf 3359035) (lf 129749620293668) (lf 1140957189)) (node (lf 7315365931) (lf 900803493995544600) (lf 7315365931) (lf 7315365931)) (node (lf 1941701) (lf 860280996711710732) (lf 1941701) (lf 1941701)) (node (lf 16040943791) (lf 1044957723861254236) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 3260781) (lf 7453331375972059414570) (lf 46731190509587)) (node (lf 31339638464533) (lf 900815588623450158) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820693) (lf 990873288258060308) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 7748479262460251439112) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 11678277678) (lf 1062970465587003448) (lf 12550627475)) (node (lf 4094124085) (lf 136351656640566) (lf 4094124085) (lf 4094124085)) (node (lf 1567320846287667228) (lf 1062972118746890278) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224719069) (lf 891789696731381772) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355786375) (lf 3326229) (lf 9002893894868871446548) (lf 13355786375)) (node (lf 864779649611399312) (lf 9150449830861283524624) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8486466154191170060422) (lf 136355548954736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 1004411581708681284) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301723147) (lf 3227973) (lf 1098986069003108388) (lf 5301723147)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1004411577950584844) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 630578718380752904) (lf 16175194345) (lf 16175194345))) (node (node (lf 83572884127876) (lf 3424633) (lf 846774590507515954) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 12214255668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 14965735460) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 9003056017858387312648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 9003056046445689634876) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 1004423674591936554) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 8707745985290935238668) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9740205143287027277828) (lf 3260709) (lf 882796790993436708) (lf 9740205143287027277828)) (node (lf 10847144907794593103878) (lf 7084252369413516525592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 860278797419986952) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 909835982755938374) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224988445433233416) (lf 3359055) (lf 801731996895559718) (lf 1224988445433233416)) (node (lf 131954281660560) (lf 102265050841116) (lf 131954281660560) (lf 131954281660560)) (node (lf 131955221397648) (lf 1098983321835044876) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 3506559) (lf 8707746006181656166450) (lf 14429642887)) (node (lf 66524279136281) (lf 1080973869248479284) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248285167688) (lf 120952655151140) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8389615675) (lf 76969572335628) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 13825761358) (lf 8707908148962381332554) (lf 121506572181645)) (node (lf 1564859) (lf 136352327729216) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 1004418177570586674) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 81367618846740) (lf 2023615) (lf 2023615)))))))
set_option maxRecDepth 524288 in
private def p39700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c859835521422c3486f88ef0f421c8414d833d0f3607f48614b0d84de48aa485c02f0062436c4858ae7852641fa485c031005e436c2f785ed0bd212d42ab883911ea20a4443802d200635946b48029000e000413a886304f6434c1a9847f11de0a6c05682b30f3606ec0f88243246e049c033923b030523be018802f005a400c6b2908d057e430c0fe8ae7161a1b1417548398012000c41c488ba476090a419c8331115218e0048007000218c413f8447106b2224300c92311dd0d4603980dd006200bc01580290012000c00083511f0610843008f910c42242a300c02f005600c47c183510c0600240018835095e12f47c38f8b0ce612643d088f3104a24cc49d89530c021a6c324853d10c5490e3f386d712ee49064bc8944a47f259447948e7904a239a86ac007000218ac13f493591ce18b64b2893280e301c4260862c911b259444640718c5a00c40178071107b131c86e4071805e00c4038907f0c5a20f40e580db00e6037407b80d50052002400184b50aae19cc24c88f511f620a441788e911262294869842300d2190c9168781926a00c4017802d200635946b48029000e000c86180d30f02008405582a302b20e3c0bb83e70822090a49ac2bf0f0122f601081608c5b00c4017802b1f0622f4316490d91de195c4178938917b00bc01580311f06108441e807301ba00a40048003000222f4485c439095e11e47c38f850ce612643148447107623d241ac02f005600c47c184210052002400184af1f0e19cc24c88f5105223a445288351f0922f641e8603005e00ac0188f83005a072c03980dd0052002400186211f2212bc25e8f871f1619cc24c87a111e62094499893b12a6180434d85e10c921c7c298923e917305dc12148a7906622f2416c82d121522960048001112f18a4223488f905224d2431c6570bc21c7a41ec07106a200c401784c120fe0a4c86d483b905223a2038c1cb01b601cc06e80f7006200bc0148009000e0004038879b0c5609fc4428889104a20bc49988ef088e1e04018802f005600a47c18f85084211e421c86018c02188432b875d1f2120e63398498906b11e421c479b806200bc01483510f03034c05684c1211919e647b895b121119de210843886a300c4017802b005224347c18f8d059f108424284388447259c443407181b601cc1128223000e000403883510c5609fc4428887104a20a4499888f12520b3c2ed86750cee19e432a8657101e1b544a2883d12ee1d643f342cf81b6088c10d8215005e00ac0168009000e000c15183c503b2218c434883d107222fc44b8399059e1e0430185e486a3072c06d80dd01ee00c401780290012001c001800106a209fc443882911ea1e6c06980af0aae19ec24c479b806200bc015800900063e0c3178675095e12647c343518396036c06e80f7006200bc01580290012001c00185df06a20f1415f82a3112620bc47d862f01a602bc24c85568c5f3e0c316c4bf1f1d0d4631685df0bb201c40e580db01ba03dc111821b042a00c4017802b005a00a4004800700060764431886510d220f441a8839117e251c44b82cf0c5e034c05783508c5f00bc015802d00523df47b1840d825605821c4c82f11f50d462ab849911e623ec412882f1276224c15183990fb21dfc36b869a80e30d4406d807104360854018802f005600b400380010c5e09fc4428887104a20a445c840d07220764452886b071220ec46a462f81b601c4112822304360854018802f005600b4316862f0f360e441ca81d910c620f44bb87e7114a1d9445348a59efe1304859440d914a223c003800500060c442f182a28713088c10a8355114e0e24408840c921b3e0c30d8f8c914f001c0008355071620dc13d489192ca221241bc88512ca22e23cdc5e10bbe001c002800306220a8c453895b11210d4610d8215005e00ac01683d703b221a441c8897059e19d41a8800101b6001c13d8887105223d4017802b0396037407b80310052002400184990f363e0c2578f868f3b18ac32b479b81a602bc2abc4c121a90d46017802b07ae00b410d821503b221a441c8897059e19d44338837115a219441a894710c620f44bb890d01b601cc0388225043e001c001800106b20d54182830306a20a8c305888d111e2094414890f1276254c443827f0c5618b4318879b0d361b5c407871f0a56155c2c3479b844a088c3ce879b0fcd48fe7b18f89247b04b40b04853929a214a91dc17b02fe009a91cc17d02f2009a91bc17302e2009a91ac789037a1692919c0db02052eae111821b0efe0e6c3d78aab917e25e44b4473987ea1032045c12b063d020e041808b004d1cce39c85eb0e652a7e5558bab070a0de454f4bab95562eac1bb8aba95570e0c1ba8381155548c613582e905592f261df8bc8a45f149c29d91a2a45b117c2778460a45704ac383831ea45308ac119820aa44f094c0ba81a2a44b08b411a820aa43f47041a390baa43b09ac2f98315051d486e90e921f2435488e7d98f81066a3f5a90fd21f21a20c9c8bd521da43a0cf41928339215d48863f887e903760eba90fc32b0682427a90dd21b243b4874198834721394876860832d22d9486e858915f066a467a90cc06100ca090a90bcc5b0ada314290ac04502c1484e294853b20cd48469089213005600bc7b15213a4223bcc01a8ed8a42300b401980391db5) (q (ReplayFast.packedGroup 6 0x24bc2f2422790ea089a439c873044d21be43b8226906321bc113401190620042415c82b0021209e41380109047208c00852fb89be12b21ccc3f707310e6e1fb839a8b2b17342ca44d78ba2135a26ec5d109b9136e2e884da892f107424b449b883a126a24ac41d0929145620f8514a427150c90952e784da4b9a92ac3ff24a910e6210843882c7174c0b152af87fa4aba947c5d5251d4ace1ff92b2a54f033c95352c1884e4b02935c71124d520be20c882e8bdb017c2f6482984de20a2926c3f72499435620d90d4a46b171491a42eb88060baa276c5d709d90ab613682ac856309b415842af84da0aba2d0c5d30b4112b621284ac811709bc045436d88020db21b8c40106e10dce20083728a3b109c28e43b387fe0eca1d6c3ff07590eae1ff83aa851f09ac14742b384da0aca918c0b124610c6e137831a863f09bc18f4525884e149228fc4270a3d117e211845e8ad317542b445678baa159a2b2c5d50ac90dae200836a86df10041b7432384de0c8a18ec26f06390c861378320856b09b415a44618846118222ec42308b91166211845888b7108c22d4523884e148a2b0c5d50ac1158e2ea8562882f0ff420b45a98ba616a22d2c5d30b49168e2e985a28b4f174c2d352e388464b8a95dc42725754a8613692a08faf17543eb524784de491a431c40110c54be630c8730a5ef08040ae486192c2218297ac21b03b121c64388226a5e700ec21852f18be61cc2459c96111654bbe0308242a5db4ba439252eb83760812974c8e312ad4b9e17080b105614b9632086390ee1017602e806909194b8e034864308c14b8607780eb004d10c620c8430a5bf10043a4817506dd4b7629585450a82415a96dc7890b8a1f42290c4270a414b6629c91e890db236443652b1836a1e0c2818594a4ab1e2c1d641db818249540ed50d9a562435c801853321b14b5e2b68bf68873010c21c46bb8af615b456b46b98d761ae42ff52d5880205d41b5495f92c2257a969c2df055d4b4682f852d23d94b3e83791ef0a6e4812966c7eb0fe61f32290c7110a414b2e2ea874f08a2159a290c1370a414b262d78c5aa58f123426f8460a58b011431643af87fe0eba961d2b704a608cc1045217a42e140c62a52c1825a148a95fcd810a4e35ea95ec323004e0a940e183b0a577174c2ea851ca573190431e8806861f09a418752b784a6066a95ac427025a1482959c78b075d4ac695890050a5e401a958c5490a6e43a2957c819082d4ab62138520a55718a4029865700f6490649c88479246211a44cd24111314aa606d82dca54f09541f185c725450ec61ff83b0a54b0ffc3c583b0a54706ec10552a18d1a02dc159529f8c0e195a94ec6c30d7e17fa216c41908594a6e24684e508c14a66916848ca52f29dc0608b28a52b15f460b52938aea15cc60e4b778326062c7b44b6388ea181c2184a9b89c212b2547cf1903164062546ca9f151a2a3c5ac838716c52a3e1bd837f16ed2a3654f8a9b151a0df454752918fe61fa43bb528f82ee1592946c3ff0e061c1c1d9528b806e4a12944c22904660672943c3ff0e061c1c1d652858c1a10ca471c92311c52176114823303451bc6491885c8dc31bc43708806a50718743e38730a5031f24399527f8832074c417924524fb239442fc8cb10bd1e5e2f885f30f2d49ee0a381dca4f320643e952778d660fec06d82daa4eb25ac4b68946a4e71acc34b86d488172034205527191462162937d259102a201a936c4230bae175423048a392ca228a0d2c1a50c26183c8fa41a5a1ba182c86f41a1834208ac0d2526b826e14921afc3f906bd49a642088dca4cf00c42175265804e48e418b836ea4c72334930c979113121964b68864a4bf096c92ec1770345496e92088fea4b31e1c3c285fea4af1a14363525584360402929c7890b8a1f4a928c04500e2009a927c17504b6068a926c783036a0e62925c3ff0f261ae440352498ba60ffc3ca8806a48f1c4409b831e841f1c042ff87450e6908361068229041d491619b854d023a0542915c60904e543563188057089141fe12c81a29f0f01e4573c87b1083259c420493d82561de602281fd02c11dd63bc87eb0ee9242e40b87cc91f7239c46d45ed8bda179c240845c91e7096c0cf48ef84a6067a474c0d303ca07c4121489392b624f2445c1f7021a034a443c7a30e4d2216129825b07cd218e3a9818106dd20f6055883c90b723cc4b288da907b006c00a80a90222026441cc199032e090a417c6110076153421948298e1e1e5419048258a72047c0a847d78ea606042b247d590fe1e6e4a1885a8c5f1dac3b6880682c71e242d2415d82c6005c0ae462d815a034a1a8c0ad05be0ac2038c129024e090a003c00700e213040388031005e20f2039c62b21aa195c316888480e300c4017802b0c5d0026314890d1149001e03880db00e6037407b80d506a2001c26080088f03175c36284ec8e430afc84a4557a1220afc8634009806200bc01680290012000c6b48d65200612d42ab8673093223d447d8829105e221c474889321aa229483f90d304d6108c0348643245a1e040f281f10192222a003c4c1000d09ee3ea87e90fad001e018802f21b62b9c485802f006212d42ab883911ea20a444388f3104a254c26290d921b61bcc0169003000e000413a886304fe09ec86985d90bc218941a9847f0cde) (ReplayFast.packedGroup 6 0x1240cd54318c3610e2a17c705258150b635986d4a8570ef40b7874106060dd41af840b115e2332a14c813265f0944997542795de2e041e48b66a84b14642b453758e1e4dd2a11c77f0f5d4dde0729376a843086c081541f819e0954105541d80f62b9e5738272a8370144018807b24d210b2a0cc1c70f2a1692074c0e701d2009aa0bd305081d50560d694138efe0e621b0c74102de0d82a08c3dd053a4d82a07c8b3118550364608930a8171854218532587924c92a04c6b10da94946056826d24a1501e39f837f0ed150162d885af1891500e1bf81670e7e0d82a00d40123861d8490754018eba1d9c8e253ff8aea15ec61c5293a5262b7c56192958ae22b5a949d293252a31529fec6970f654fee0c08568a7f306dc10253f7826a04c412153f584164a8c0dc82b2a7e70ffc0dd8242a7e306ec1d853ef837a12942d353ed85060baa9f5d2e90e3d4c360dc80ed26194eb60b793aca7d30ee49f3c29d26454f960f98070a7c74ed490d53e18092057a9efc39b0e724f7646088cea7b702b49ec539ba73610ba9ecc68305614dfe1f1937ea69f17049a753d783764aca9eac37514a94f4e3838734a7a306bc2d7927aa79f1e0c9cf487390e604029e6c03f01a54af695e81d8a78b4f140e0831aa797187439853c5a48e4f1418e53c98d160aca9e3c77d0f5d4f1638785a4a7871fcc414836ea783010404c53bf82f20daa9dec0db10ae25e29ddc36b0e9a0c829dcc30324994ede4a786d4a76b04ac18d53b38302159a9d8c1770acd2eae14e8baaa73f0a7493b939f07354ebe14e9276a75b1d041af53ab894e4ea60e285a6a74f00740ac53a59016092434b93a38182499a9d0c86d03bd4e7e460889aa64b06b43bf932503bd4e7602280d2a737195c9ccc88f11b94e5e0209273004d4e5631f845ea61f1e24987539382ea067a9c8c5e90bee1cd2993c2b1055a1a34993538fa55625e29c6c29b07614e2e30c8734a7131ce40ef938790d623529c2d3450861020e0db81b901054e0e0db81b9004d4e0638292b490e7214c439537f83764a929bec6210e694dee3f587f30fa54de63a58806a6ef1adc26c53758e16201a9b9c6b705b54dc612b92a2a6df195c9b6c88f10f54dae3c983b0a6d3036c3599266a62f0f5498b52d1a5a204029b3c0db02014d963fd82eaa6c70a6c93b5361835a1dfc1cd535fa48e0eba9aec683055d4d6e31086769173175445c5359901a4d5e39c87af12aa233a9aac15702aa009a9a9c29d07354d4603a8102a69f1e249a6c1bd261d4d2e359932aa69303049a1532b90264caa9a3c273268b220c472534381b60a74080927726834984427533fa4720dc299ec0e509b54cee12480c101b61acc40593398d2e499a99bc7950b514cd60ba836ea667037426d846f0dad4cc606d932f8e724c14080532d8f1e06fc18c83b2a6574c24994d2ff0da94c9e0e385a690e3219443853258f5e21b64368974a64706d43c1839aa643077c4348100a63f0c4c1b5531d845a08ec0ce531b82ea0dc298cd3050e714c5e4068738a62b06f42d353138d621362988c64308bd4c3e24f85a6a61b128c05c52d38efe25e4359829d128a498445f92d305b52eae3bf87af175625a493082daa617127c3edc1c70f2a169a36cc7fb0acd1b4e36c87db0da54c26125930790261ce2982c85511a94c0e4a586d6a6031e242d352ff91ae254297ec82311b54b4e10d839a90af215c08152d191fe213a963c6b705b94af6082886990a621a2958c82d11c14aae93a87aea55308ec0d15285819e081a93fc8e310e949ce02c805b048524be113892ea4cf040436a885790ae2542932c0dd0205491609b8711064148b644a82caa457004c00e8160a42f09bc95e41db8492076a474c04511d12d8e21292c69537109454d4981880249924bfc6bb242d25f623792aa92f74b749684979901649ca4b6c5cd256125ae0188b6292cf09ac969496587f64aa2205c3f50815258620c928492b71064933494d807649fa44bc41b112d2496131922a911700fc4454923807649121a8c26d06a10c36134830c881f0fd420742db87f60b6a151c2670545127620e849c9207094491944438836110a224c41b08910d861fc836085030994140427d84ca09f213fc26504fd0b761fd82dc85af0fec16b4499883a12621aec3f906b90e5e1fb839685b30fec16c427384c609ca188c269062110261fa8408880f0fd420348d9884648b2217c419085d10ae20c842a886710642194513883e144a222c41b0889111e20d84468897106c225450f883e143a28bc41f0a2d144620f851089b3174426c486f91b221ba46bc8d911ad232646c88c8916f236445b48a191b2228242bc8d910ad089e492822690d7249443548cb924a240a42ac92510a9004646580109107232c441484991962122454c8cb115124564918914929725344a54901929a240244ec94d113922b64b088ac92ab25b44b548c192da230244ac96d112924b64bc892c906325e441848ff92f223fa45fc979117d22be4bc88ae9287250c4aa492192862482489c943122522ee4a188ba923f256c48f48f792b623da488c9671221249e4b2892690472594411490792ca241a3f3c97d0fcd25de4c087e6926325ec3f3492f92fe1f9a496c9770fcd179649685e4925724ac2f2492992521792493c9270bc921de49885e490eb))) (q (ReplayFast.packedGroup 6 0x319e00b801d288513561ff84030d0652821f9c1151b69048e63f94a90246323463f8cc5098e520a091cc8d2972048c1f99499293e0ae46e243f3991a31fca548dfa824752e46468123293e0b1c7034123813e1074a6794b9190a00bc0368c8d292618241318c7f28fe0fcc3488deb124a21e4440887b11ce211c471888f1d1a37cc72d8c6729aa5344a2c86290892111ca59882300f2195432b8e6502d61ac426a824d0246203c11393b6a99f52e464684bf0982527c70382c71989527ea548c7e990b31fca548c84a93b027c2c5849a990b32346428c7e9bcb11bca594c8d991a52e463f94bb293a527c15c82c7097e3792a4fcc7f297652e465f82bb097e33e2a4ec4c11919374603c92410ca9323663f8c8d1ba2533c63f94bb29720ae4a4f4dd1a972323463f94bb2936524c3048dd11d19526e66a82b91b994d163b38656991b31fc1488c8c99274d144924c8d991a535c63f94bb2972524c304947f192610bc6e88c830576131c6544dd191ca220c63f94bb191a52e4a49860928fe52744928dd11bd60aeca4d54d798fe52eca5c8dcd0576131c73a54cf852231ba646cc7f052252e40178035007a32342608c6ea927524ca6b94cf098e3b2aa67d4b9292631fc15d94cea9af524c67994b9292631fc15c94cfa9763782a64c09f09313a36a5c802f1d1a10baa5ccc7f052252e4a678c79005632d2a5cd4b9299e5324a6b54d3a9a600c40158cd4a9a7323401b8c6ea99f534ca6794d789823592670ccbf29323382a69d4d3196a362ca6b82c11aa9535ea5d8c7ea9ab32340298e5aa9a7533c25f8d64a9a332342378e5aa99f524c6c1860718fe51fc1488c93085e23744478d6b1aba1d9ca1f4e8da92631fca3f847508d23a32a66c705255934661a0834b1a31532e1399345085d532601e803118f1531e5d0837f17c953166ac94591aed530e1a08272a9831d5c33754bf806210c49348078a97b1b943374c9388ce11d464954bb87fe1004201947b855e51ec15654b9852231faa5bc75d182152d630e87c50e5d521601e948504e552ce029807a9c4b38945ca54b18ebe2e52a0ec03903125072a56c5f70e6137aea548deb1ab252b46ae4dc18f8e3702a56c3ff07fa0cac1928d9126db50e46b04deb9bd64db419683271c5e52b46e08e0ca95f004c00e815ea95b1f1c70654ab8f8e1cda9b6d4a91c120ffc1fe8d9d1b8a0adca1c8dee9bd752a419a83411bd5194e9b68652a90b21ec447943ea70b4e14139548387fe100ca548d591c0e52142f882bb290532161488c84a90b0ffc2008403051e006c15d9484a9530ffc2008403294f0c7418d85f3294b007414754a387fe100473c8d511be5528605682b4a93f0a44641549d805e18a4237805308060ff447288dd1092223c03c865501ee1b2417f549b87fe0ff449282b906660cb467c8d471b323942a4cc3ff08061a3405b82b4a92f15d432b5495a6da1952a49c29318fd52463788150a91f19ec24c548d90463a1e43c82729a57336c69581d31d0d520630283372901522e41688eca6df18249b78924a91315d4538548794660df451a5485855a3712a41c2af1b89368e08e83331b45520637d945ea8ff10042018ed18c8601a41474e259c4a1d9c3b08ed09c4b38943ae8e2ea8fb00e419f81891b4551ee2f8801b051d51e608a82fea8ef4d1c2195475910609ca9c3d38703b951ce0c9807aa8e3154461d546f8c52110aa36c05f08bd51ae053867b093551a610183eca8cf1884a32c4870871518e10183ff07fa51863e483eca8bf1d742a28724a8bb227c42a8102a8b71c14397545987fe1004a2bc1370e220c8a5d4cc0306fe2ea2a2ac40307fa514e37982fea86f0ffc2018db89b3b0ffc201935c9b3307f41f34d518e0e0c7263fcd51286e366463f83271b395146238842ea88307fc90a54338e0a1f1439b4dc187fe0ff41f44db9815a0ab26d1c14f0faa2492685c46f0c52014c2244c7f9b3a31fc6858da328822e54a198db905321d7c04b8dc1289f188421c5433847a08bca19944d812e068aa25c039029e511e3ea8272a883512433694338c3608f411794329a1731fc11e822f1a16067aa1fc4670c524a7a6dac40307fa0bfa685c03d0c2a09cc44088e31a1631fa6d8c63708bd342e6ce87f10ffe342c6e087730ec22e52685c23d045e068c042808d012e36746da8b950ece36e430c87350be61c146858db10a5210c2a18c6ff024a144a6dac23d045e068c3f887ff1b530a5c3bb4d0b847a1fe411b87ff08ca36a422f845d0aca137c382812d25821cdc0b085c50b4d31fe6ce823d08021ffc1fe8a8d287e5104a25866d0cbe511c6da8da30c2a11cc232827318fe36a4440805f08be1bc42b294311a160104a1ac12d02bd50c6a1a818d0a86053a6dac40107fa2a343368619286219dc63f80490326342c549853f097a36d2a25c40107fa367454694498fe21ffc3bb544788020ff4a22cb5b15220dec5b75443822e0262a20c7f10ffe00a4017803d18fe368c310867709121ddaa1fc40107fa367454687f10ffe1dcaa1bc3ff08020ff418e831b248e4ed4383811b1b62342c6e08539069600e43098273110221fc3788943029e50dc0c28757151a3672a1ec489286150ee37d8724a8731f1c1f4543787fe100418e86f70e0e1c946e0543587fe100408d811d06363662a19c6772862) (q (ReplayFast.packedGroup 6 0x538e25a84b319ee538c76754e98baa30e2a70d4e129be3512a70d4cf29c1539e93e814aa9cb1604488c91111b9538e1638d86a9c314a475a54df8a9a14dc76994dda97a3ad2a6dc8130d620944a6bd303081d53563c1940d27714c0e98188d2a87f175c03d807708c603dc27f4c738aee30e249cccf729aa535ca6d8cf718e6181ca1f893911c610aaa6dc529299e33aaa6cc12d0a49535e67b8cb3007631cc303854308622374447943f29ab1d9c66754d18aea2e3aa67c5d50ba652e2a5ec705257552e6096851ea953109c93554a3869609caa50ccdf25c632f2639c5d50bae118c23a846718e6337ca4fc05f08b550fe30385d50bae50fc66f92e3197a18ac32b846308ea116c02f8c72a9231e540e383b0a6af20343be9356a91b1bf43bf8310a62301a4988548990361ddaa3cd3990ca951de2388607268951d6a448a76a8bf1814a2f5469871e0acaa31c05704fd51864608398a8730ae479154338bc614529fdc63708b94e26190936d8bee0aca958c75d0e3d39e6289800d089139ae1a481d1104939563c485a09c870b7c9ec430986120c42717c62b00a209fa703c39d0641380e04f8dfb8ce612626f9c78b0f9d3716314846f0cad088e11188269a9b217c0a74d3d8ea64fea597c035005e3b8a14fc7f9046e331414f832d19a234946768b2f19ce50bc2d3848f19c2370415d8cf8965f14ec30a803d165e0ad45ccd2b108652cbe1968cd11b8233e42c582bb19c10c265978272853f38bc6688d2519da2e64670853b07fe10045ae8b6906120a7a5cccced0ff208dc24785a7285e339c2978b989a4b0ffc1fe820128c1165e2cb92c0973700f430a8432861715f459442a18c2a00f4139409b910e0a8404d830a9667184c37d8273061e2cbe4518878861733544028df31a4a0ccc201830b165e50dc6e683ff053a2da2185cd2507fe0ff42a2853f1cf22e6c735409b8542221c4028b33195e150c4028cc51a7a32fc08e83330c2a00f420c83ff0802100c5ae8b69165e0c2c13988791106026a69ec11d0666150c14f4d139062233214fc12307fe10042018b5d16d20a7c5974b33966614ec59985431a7a518c2a08d4c9a1f092c9c44b9b84065182599d4370c2a00f45998dc51a3e343a599cb9b1666344c7018d1988060ff437994789a27344c704834b1a612e6e5998d191aa90a7e14f8b9a9a63185463f4d19866a0ccc6a64b3387fe0ff468c8b3305760fa43e38d469667029c0918403057634c4199811d16662cbc5cdc615007a1064132827729192cce1ff840108062e6c14e8b329a630ffc1fe94391c0d34667218dfb1a620ccc08e8d1905763a8a68cc615007a0ffc1fe87c71a31390e15d84bb1a8e381c30a803d1a3f0ccca3b4d1987da072c26ad44702a10ad609286ff0a290a864438805056a37bc71a8d1f19a200f430a833304e6220447182a11ca225842a18d1e854300f430a8def1a3e0ccc1398879083213546e582a10a6e15242a68e431c92346472a52718f8a0e4630e87368543048c13283ff0802100c5ae8b69165e0c2c15042b5910e0e44717409b824609941ff840304f209dc43b88230ce2026c15a4e2f856e0b1465f8d9d19f10e46443880507220adc7174e6586aa0e2a717d4371b9935660c5807a9aab18545eac03d28ed0e461ff8d551ab2344c1968b6907222f526acc3ff07fa0d145b483b916e1355615b854317a92d5e1aa8b569a331874a194bd5a86e343a4b1c8d712c5221e4028d65110e35725cfc811081d2e662c58b88968f2d1c0a840a184ca028402a8010910f32d45ea8b991a320ffc1fe8b9f1a0a15244434b9f87fe0ff40fe83ec973334646ac812306aa0ffc20083fd1ac250dc6aa839117320f4c5cf4d199ab234646b0832502460d541ff840107fa2d5e5ab83b916b134667178d7707fe0ff468c8d7d04060f9a68cc5491a0a011468c4e2f8a6a14bc6c887c91af935c62f494ac9a3307f491e4bd59ab2048c1aa8cb517aa18343088d8b1a32364269bd271061d346626a8d5507fe0ff468c839126d934661ff840117352f566ac8cb517aa341468c83ff07fa0c946cc8d609a33048c1aa840116b92f566ac811d00760ca40c6814f168f1e6c4708432900b346469b880519692bd64118858910f51a46be4805a8b20ffc200840307fa0c6c9da831d023600842fb8707056a355444383e91aee359468285370ff20ffc40287f108060ff41f38203246a35f43e684bb1ae2162c5ea829d168d255e23f866e910f36446bb8d651a0a08bc11b8d610692255c4438d8b099e35f410487a503aa2bd24abc7f90fe21f3c26787d0910f153401d83ff07fa0d243d1888716da2de44ab83bb292134de68c8d370c22359269bcd1907fe10046a88d909a330c0468c86150c26528a68cce6528ea34642a1803d1a6e0d2c139888111c620ba69bc03d28ee0ffc200833f063a1c1c7174d19a8b20ffc2008d511a6e00f46a68d190a6a51daa4cc03d067e51daa49c6371bd551fe30b94bc9ccb51d4a2c83011cca349401c947f292609cc37c8539023e21e4440887f120e1bc44a18513029e15d439254938602528aa41c051031201daa3fc34b2945221e29c86f9110d51d61ff840127690a8613c82a1124d4edea3a89589d1b048c72dc275053137ae379866e991b014403d4c858ebe1c9263fc03d124a220447184710861) (ReplayFast.packedGroup 6 0x19cc3b7852b0eba30ec6208a110a16154443b850d0021124624884bf1cdd124642194cf1d621be426b86051d3a027c20e823f0ffa14d421988db120e249c338867b0922377c15a85151c02046c6c082c31c9a0e744b3837106351246a678eb1083a17542eb89050922308a26bc5d50bae18ac3148db725c63a2a06fc0e3297a25fc28384d71d6239bc29480de8a1b217c74540df8176038c4bf850701be135c73784d1006e181ca5e8eb1013e08c411c85d30866236c91f89070a1a126c15a867b1c02377ca82839d1712082c72683d716311436421861d01c6181ca5e8eb1083a17542eb8905140a308c5018491126e04942868e01124e1c1c31287370d4217fa49bc907297a3ac43f787fd0a261bfc700877727a52416285882310be1544745485f809617542eb92e308b636dc24080511941210e1318d8089af135c29394bd105714ec73444d78176134406f94bd2a12162c30e8d7b05860ae47238ddb0f8e1bb407cc6830d55037ea5e8e991d3a398c30380370a5e10cc46d890710563a9c30e80df056a37f438388430e6d037e74e94bd1d3214bc01b86070866236c20f85d50bae163461c8c27140e142c06f85d7184e175461c8c690b9611c42aa8551181a3a0426b84fd090224145358c9b01f221ba421c7c71c820b0c6ba482b81761a44268450781c61884024867708c612fc243847909f6141c42f8ea68a0f52f4283882b0a4e2802415cebb193e3a14301802b00a618a441588eb10861122415c8f71055210e4218937292e50fa500c5d31253162c61e4507813e1074a5e85d51d623b146508e8b0c0619cc01580530c52154422488f111d620ec30088f70936141c50088750a1a0042283ceb10a0e24a413192be994f0b7c147497f9a6a3504a5e8d3b0b16174c4bf8c3c9887352c1638d0892ff52f42938d3a9247162c15a491982560c8242fc2c71ae920ae339949d0eb70b1c6bd47258d0618743e385058dda1aaa187cc470baa4ffa071c0e31d7e14146a2830f0eb639cc31080490cee52f475a94ef061e52f475a85270eb639cc2ea85d3186e162c3924505861e1d6c73986210a0a062ca328ca681c7038c3adc30f297a3ad4294875a888f015c31884468eb71ff43f785d50a0a4ffc3bb8c468e7b171c1044725895e3a82284c82d10550c3e76987ef0ffa1dbc713876129d62e52050c6fb10be184420c8337124604743938725048e06bca468311061e16c42ca83c902ce246448d88b3119221bca0180a126c11416a718ea10a0a19cc4bf8e730a123afc39e8eb50b1614bc621875b1da61be428a800f000a126c636c85b12c11d6e3ad8d86988719cc484882d11ee238424d800312c11d6e3ad8d4512fe39cc2848ebf0e7a3ad429794e31d42162c2828673007a258446d923f120e126c15a80a71c0a378c383812b06420e741628e4e8eb725fc73985091d7e1cf475a852f0a0a00ec08f896111ca217c0a78d87067e389a39ec5091d7e14144bf8e730baa174c213926b1c0a533c6a2803b0a9204744b088e510be053c1998d868b27017c93645098a0a25fc73985d3098a33dc28485c90b26537c6a282011885164e2e985090b92072c4bf8e73098a33dc01b85050baa2584472885f0592393c1008d452516052c75a811b0a3d14264bf8e73098a33dc01b94e31d42027c282860d0ce6538463685cb0f3239ac3e48ed31d22258446d88e111be48fc4a188930936380c34d86b11c4e142475a86f90b261c7c39e875b248514264bf8e731d22141430694e10baa174c213926b299e14247028d45066e1c9a748c54d0a6a53fc6a24e6b8a0a310e1648e4e92ff12f44bf8eb51cd63b4c282869129c63a843fb87ef0ba63afc3e685310b161e84621497fa99e25fc11f85d50462174c28f92bb002e17ac33b8487033939aea6e862112fe538411f82310aa23a446de819d009211e433b4dbd8baa175c6de45058a0a33dc2638ece8a0b3b3ca718ea10a0a130c75f84bf1ce652f475a858b0a5e54226dec05f08fa116a282d4e31d42027c7678ed3288e3afc73594cf1d6a14142648e730a6a00dc30884331b7a236a282d4cf1d6a5384282850b2a1136f62eb85d529c2154474892e31b7a0994a718ea1083a25fc411804b00a2116c04b8ca69cd73b4c6a280332a223ad4735879b11c220bca854e6b823e543c01985d3029639ac0e58e4f0f961722a88d50f0baa174c213926b0a3e381408d83370992053c739879b11c220baa87c54d2a17132473954479d9e511c01b84bf1ce5511e7699447097e542ca7f550d8be60c7aa85d4e31d42162c7698e730a8e54262e98c3ca88f35140e9854b1b0e184c1a5944702a535366a688e4aa0f174c2eb80b70d1a12b2a77c47929dd541609595038e0e0c82945c033023e107c29b94e7251554063e485c8a9fb006c069497fa9fa53743f787fd0eee25faa7ec7ef0ffa53f43b78d4512fe53fea678eb48a1317542e985090df63ad49358e0481c712f473940df81be038c411497f8baa174c4bf8ad0a9fb3b4c2a28ad0a9f70e741f454f98baa174ca5454f7873a0f9aa7ac12b02bd53ce5428adb0b622b82a78c7070e6d53be2a88e90a6e703949b954ed8d4e13faa75c3411b0d53862ea85d329d2538475f94eb18a253b4a678eb50b1614bc75084af1ce553b611f8231033d53ae2ea8ad6a9c353a425e94e11ce5)))) (q (q (ReplayFast.packedGroup 6 0x514458c88e11286384c6d99243884e49aca5e8d9b1c7b52046e14e138aa230e26eacdd51c0b130465e4dd5847e08c411c86470176037c09d8b19097a36dc103848703a632040ce818b1505365ea838d97096a32f415c8d529b7f010c58c841f08d61fbc3fe864726b61dbc608875d1b8536861a5833f1c660cfca338e1296332c64642cc850a86151473e4c858a5a2c64a5e85431cd12c6658c94bd097a14fc2968eb0963314fc2a284bd1d91256625f8ec4883f107c286495383162afa286c5d50bae2c6220fc6470a1a124420f94cf2515210e1f187d0883f107c286864701be490c4a984c11085254e28689590c8e037c9218491190a49c401786090baa175c4b58e0511ca220c1398dbf25c6368474a8953057607f46ea8df9822a4b126dfc6470a1a124406f9243008a36fc15d82c51b2e254c08a81fd0c59210e2ea85d71085256632380df248612442ea85d7299e4a2c6fc92e312b2397c29784c51d15256632389589bf3191c24894cf2516037c9218df91b4e14bc2628db69bf3132c2938db692a717542eb89528a1b321493884770a1a367c6d5c609067e51f4006941c8a1b1514296850c9b430ce46cf4c8592fe36aa63fc7c70d552e260fe939c92ff12046f8493d8072528a2c9c8a304d2249c188867128d1135e0fe815c861f1894315862909ae49c42c99361061e367a26bc4d700da18a4315823f0fde08c43fe86471b3e068c3bb81930ece2b4a187c30f0c5218ac32380df0922490c5c48327067237e449e8e3c8a1b1434a5e928a92b3037c260924292a738f49718da0920b237c449869a89af18a431589530a1a52f426b928b0a5224124a9c6290c56191c2958545270a4a2a26bc6290c56191ca5e928b0a5a149c06f84d70996490a187c6290c56191c9b080df248650fc945830f0a4e14a426b84cb12090c3e3158629287e4a2c6cf864726c22e2424880df248601143b387fd0fde1ddc2ec85e118fe241425c897f061e1434642895312b2241c4418273000a14542c584cb09ad0c3e11f82310c4219dc187944d15a550fe3239361270b533c2485361847e08c409d819f0c5218ac6cf818d0ffa191c3f787770ece2b7a945c5d50bae36cc9718e84990b17642f08c849b570a446d552718baa175c64b92e31901367e2ea85d71c2e4b8c6cf526da99e36ca921c5d50bae528276bc891107d3b4e0958ecf808a057a748c03d27092e262ea85d7171139e605682b09cc71874a554df18baa175ca4f4cf7847e1ff41b88b0c9407280c19383391be132ce97182989407383c1968dec927321244784675a9a22a5a285c93919b1124606f8cb30922131c6a5449181be32cc73c80e30cea12442858d288ceb3424131867519ee353c73180e31406182420e887511c63a446948ebf807a10ba748c0df098232ca67bc0df1966038c7488cf69d6b238c2174ea1807a532a748c4911d2218846944cf78cea038c684860904c6280c06f8cb319ee17a43108d29083200f421788db11ca22444938883057634441628d2306a2343413980ad05660ac4168839d1a2a0c1413e4e978ba6175c05784ac8ceb19cc33a8d352a0e3442748c463092234a4739c0470ced33de67b8d0901be32cc0718e73098234a273cc4b51a6939ce13186091406107c01e842f11b6249c37b88dd111e4a7c735c7570e69398e2ea85d30df21bec69d94a91a2936f66de842a9987330ca838ce49ca707f41f84e4f863e0eca713cea70b163aea702c0df098e24e425f8cd898870bf435540df81be12cc6214cf7a97a34ea621ccf71886037ca838de78582355a6f1c5b1187936f69cc929e9b0f11c49cd4d45a73210ba67bcc431b1d327e0108158892312442338d2e9887037ca838c4318d30b1c15c8de6988712cc06f4c2382560562500c47512b5037e62180df1402308c6348e530586363a634cc9b18d2363a64dc2010ba65402634ce2d01c61fbc3fe8ed70ee21d7c1a08b949847037c25e82c70592038c30180df140231a46114a6d963e03045364c23a99e038c2e98d691af6358c10085c90f321f246ca8c230eba14d437c93ea98d312f401a80371ad1310e26180de98831a0c1594c23a8a2038a5c4c62b0c522c666a992e31add284638392709403037c2618c42892317542eb846308ea116c02f8c7681bf037c2488a011a81280e2ea85d70c5618a468692e31a5d28066a780e30fde1ff43b7875d1421142e23b846b18ee36f4697449181be12442858a011406533c3f787fd0ba61dbc58c858b0a4e310258ccebd142314f46234a038922037c2858a01299e174c5018ebd0a4e24a2501c75d01c528060718eab14061d745004a038fde1ff43b74a019d56533c74c853101c6533c74c8a01182211dc2358c9b1b7a3a02500c5d508f251c4740497f8baa175c31586291b5e4b8c74049378bc6177c73c49058baa175c31586291087369c9718e5e8a13107449181250a11142e24880df01c61fbc3fe876f0a16398c73e875d0a7a210c2c5885fa99e39a2421c5d31881142e3fe80df0fde1dbc24880e310861d74285484381c61ff43f7876f0a161d9c719450d8baa175c6e192e31d2d142e2858eab0a76533c2e98ebd0b163102285c547188d124606f84908a0f32846de8e8a8923124401a8d8089233b24a678eb10df2038c26b86051d3a027c20e87ef0baa1ff42e984911d8a) (q (ReplayFast.packedGroup 6 0x219c0ec55af88e23042ad6c8cb11a956ae00f845cab53024c0ba907eab4f04aca2055a58be617dc36355a387022e52284c3ad0a120ebaad0c1c30561567eace8372aaeb16ccaba559d84660ecaacdc67d0d555666135826f06d9565e3438e789c7b18cc33746c18d8238f282ed0690a524172acac28500d5564e022815aab131fb43fd9588ab2305dc049907eab1f15942b0817f08b9563621384230ac1562e13784270e2217faac4c66d0eed16563c181b50b29561e870846921b5561691d8566ab071c1439a55818aee2fc2abfc1bd040d55f62e085a6aab7159caad8560aaf702c415855799842304c38d8b80aaef1c5c38c8a92aaeb1eb443681dcaae71c745ca557182860782ab7c1bd0b86169aab6c5c5262955ae1ce82aea9ab1734a6a55698042007407a556783020dca579d5692ace2bcaab4c14102862e32ab3c145163953561fc94d4aacb014c685893900f1558e1f08320aac31804a31555f830a050458f555d983615f462f4bc3870e0dec5e1555b82f6148aaacc23306e5555e0b39468904f210441355558b4e16840e092acaaa711d423790d295cf2b9c03b5551807a10caaa7c071030555361d382428f4f113436347a38f4e1e8c8e0444b8c62112aaa5c1c7037e148aaa4c18106e1551e31084d0aa8b007404c5543a2b245342339152aa833fd4777846f1fc954fe7ae91f108d247eaa9ec3e30fa5518e3189462aa3f04cca8f5063a0c611bc83853a1835e4e849e35521aa423d542328f4eaa4311cc23691e483c754842d341e183c208440f1553b949e0de45235539aa7254ec5188379146554ee1bf8385148954e652a8b9506ee28eaa9bd535172a2d841bf8a98aa6b54d41c28379155154d65e1837715c5300e55c8385180554ce8798f1508ea4372a98c2a507d1546e055951aaa5f010c04c552d80b615a2a95c5c10f99548ea918c5eaa53071c1d95527a4d201fa6c3cd87051d549602894e8aa472b742bd8c44aa43071c0de83eeaa3f0e7c1904867915a219aa7ec01329f9545e85995171e0954761ce8e04aa3707ac069550b808a542a300c8890c024352a8cd5191e121194785551988da11cc86954e1802a5382a8bc469216954560168f08aa270e8c159551180e20562a87c46f08ea4792a85c1fd02b2542601080d2a9ff0a0c1b854ef85064c6aa74c03129d153ae241805f27f553a603c94e3a4d2256a4afc95f1291538600d8098a9bf04bc18f54dd80be1172a3cd479085d361e00d82b08a1302d4158426984d2142254dc6071b0d26063428a9a8bf717ec4c054818e965202931c25124c50a7e402829e921314bc4844b33866a2cca6d1c0391b4552163039484a83b0cfca0e53fd90164ff2969c3c725a54cc61289330a91b1504a4654338c6650ca936c6bb24d9534608793cc99ef00e467b4c7f8c3a31fa49bc607126d51de3159476a99700dc2194ebf8c2a3afa979c17d25e552ae1e89308965f00f459754258e965092a0ac3c928294fbe2e193eea62f092c98b530f8b824c3a9a6c5c3269925ae20c896aa46b174c91a54a387d20fc4a50c1bb076528063038a00a92f11cc2a18430a91b18442398430a90317f42fd923b004e114c2b3547d80e205829d9c753276551c63198635100d39961938e64a8d31cfc1af5465837a1692a28c33f06863c5aa26c06708b5511e119822b040d50fe34284aca86719f430b85fea70b170c29153618c761172999c06304854bce1448370a517307c624857915c1498e203926312c9479e315827ea2fb479c19a917c853f0a7c66a5283a6ea0c82517c24b04a2093c51749098b16248c2de891f12112c7e5438145163d49c65a880db14ed49b656f856f18a949ae181834ea4871ac406e88d511a62154465894b2666040a71ec6bd0bfd384e34b880b0da9136e06e86b109b5381605682b29bab1fb43fa87cc9b4320543b74b1984ae105a567c34b066e356a49bc46725e5107e49b94bd1c0a107c25e8eb0883f38146ea89370c8e107c09d80df097a33c220fc41f126e154425e864709222c6449b8e05085217545678da11b012b3e11f85d504620674650818b159d381620f8e050a4e1544a744e059baa52f43238ceb01be38140c68e1e9c0b37541188647297a33ac06f813b163208fc0cf8ad09bab130449b4dc38aa250c249bc41f0876191c6e180df0922533c49b8dd5052212326eac7fd0c8e1fbc3bb846b0baa174c60e87671c3e333c2a884b5098a305470d858b1c45370e6e18291126d370e58c841f08d610ec323848d181936866d08b869b7f1c1c39844d5807213526d9c1fd2589369e1ce95049b3718746cbc68318fd33de19f82729903187494187c70bee1aaa61bc2df0559302e1ce83ee92a7162ca19949c926f107c11f82310c8e11ac61b89371b4e302c09d8b191b7e32040ce89529817037c7024937883e11ac18786470c0e365c60584911aa6098c936841b0aa214a421888db11ce241c49b89270df21bfc6e18cf71b35302e6cb8607186e107c23585d5163210c447089431baa36cc2a88c0a9bab17542e992429b5f16c45914d97807a354a65ec001086130de6ea8da70c0e365c6d7841f08d617542e98e13197a13146db853b085623844a18e3d1b6615442c58c369c7b17542e98647084e49aca6794bd1b3638f42484e139baa369c303841f0c8e17542e980df0066) (ReplayFast.packedGroup 6 0x5a5e30d8676ad2b179c2f5958f2ab6148c00e845cad271164ae796918c7e201ab47d4710cdd5a369448206ad17187c33b568982ae055420192e1048606e49aa568784d60baaacad2a105d54d96042959486e74d941b956858a5646dab41c06308b55a063599602acff511c0cf567d84a21ce2921c2511026490c39c567b8d661b5444c82dcac07203cb015679a82e0402b3bc175033559d601c82730faa0522a56c61d295a1aaab39c7050a392f262f9866e96d32f241e583b916d12f265e48b70ab5717d4ad55671ace22dbc1e98b80ace30f2c1ec8be6acdf1ac4b205319a6320412b36c6b102a550a606e9428acd7179c2f886aaa7430afc86648b184920f7406093a086bf19fc355421384260844458421991a2233445988bf04320d7ab34c6630cb649629efc3b9053a204c359966905b6085410d93deacd3226c93088c1119a0e6c1089306a6534dcc9bb88cb113d107e20f80e282a7204c9948408829b054c002814cabd32e345b88a4b29b62e0aaeed5e92bb9599e62c8c610b622c9aa4bc02d292d520e0169482ac571854b15560d8d22583258fc80f163d574e36d95d2aaaf0dfcaab533d8d6e4cf2a46c031291959960178924aadb1e24ab655498ea65522a12c17b28494fbe3c893eea7af0f8c9eb529988424a6294dc4212535598e7e38fbf08ce3ef2a96c05f2a59588eb118c1cacc313949b0565f858e42229ffd26d27fe311ab22ca25134e15d450a53ffa7fe2b42b03cf7b2c0d588eb118c0c9f473e8c16382c121193e8e7d182bb1f053dee7bd9644ac3b43ccb0e8ff49ef70b2415f82c51ef55916b228f8105763e82b22c2c72c89597602f9360acb718cc36352dd889a4eca4bdc97b25ba150c294906aacb343347e982b92289595e30f8438acab16d448fc91f11bd3a8630a8ea0aca73de415e9076ac6f58dc15b82c31f45592eb259646aca32c6c588857716514bfe97f95fcac9f42f4b26c2bb2269592e84482c11efd59261618facac8f42fc7e482b9226d591616082c92115587eb0f82c1058e3c02b21c63b09ca1b1ab20d2ff260d58fe76f84751f7958f62a38432abdb3b942338eeca5ff4bfcaf6563b814e523ab1cc52d0a7e4812833c5450a7a14ac8335637a11a0af47c1563585860adc7c94edd856e3b72b19c2bd1e0143a687490070a7243c2b18c52921d958be304920eac5b14dc26a562b8c1a181c87956298c12183c30a91f0ac4f442415d90f88e4f1bec39356258df21c9ab11c56d182d588660b856f1585587e76e82bb1db52a8e1be8aa2ac3b0ae48ac54399dde50e478a561b80a23e1ab0cc0510c1e3e1e0178f8704e5585e2759256ac2b43748a682b72399584e91b81a29eb314a42a08f58aa4f256c0189526ac2358448fa852b23d558462948541240d3e6e02980511f35297e3888a5e9df700e477d560f8c1e09cab06c60d0349324e7a291dd219e47340188c931401582e78c82bb1e0957ae89582bb21652bf657e8b03078a2f1aaecd5eb2bb14c0e409930326112bf61e883b915f92e8e1bf8ba2abcf470c16390bc94fb29f4af355b597fe56d455b56099fa60b1c86656079faa451c15c90ceac0b4fdc28f4a7d870e29f2b01c64f0dad58063fd863b2b1e573aaffd0670a6a4162a92c6152a4956deadb8ac315a215dc56f55fd9026103aafdc567252557e65de837b15b957de2348fe2abeb09ac14c4ab5a4da2fccada8ab4abe7062c81b55f18c564dbaaf7c8130da21aee97f9306819b4ffc35d8ad0818f031c0669238ab434954ad092b2abdb204c36a44218846108424655eb849e092c54255e9abd20ef41ea8afeabd32f841dd8b2aabcf2be41bd8a86abcb18746df47a78c761e9aaefc233047602e491b48b1916251a245bc3f70e7e0de41818977116e2324a9dd469043308641cc546180ae0a02458d46111614bbe2268568a52b2044aef48b581ba036c5a24869913a22d2401d03722be0ccc85848019006200494a92ef051d03f643480fc94bf04dc2914a3baa7628ec52f8385146928ee1c08383147554ee5ca8a47070e28c29ead3d52a76297a9ead3d507060df452253d5a7aa2e52225c0570895521e01f809894ab2954a43838706fe293a52aca5f14760dec52a55b7ab6e15f42bd8c0cabc715d45a655e187862bf253eca7f06fa29f2aefc809180157765838bcb07923002addc12d02b50d760b3835caabf317c56e857518a52f0e383831e963f20445fe4ab9aabe2c7a554caa906fa2ae25d4cbc317514a5603295ba987730ec23884771e7530ee8e584731e852b6656c85730afa15e461d4ad9a52a2b4c2b58ad8abb74ecc9494c038c3238f25bacc0316e9573e31d8458aaef179cae7401f803e006c0098289247201aaaafd55f028e2b4a38dc71b2aee2b522fdd2f30bf55616ac69584abb32adc1238b06abaf0e0c5d8529ba53618ec2464c7398e615c42b68c0c98e731cc60b55d582564852ae9c6171c79574640187f510021fb4a388e3d2b9f17a43634bdd835e06b45ee55cd8c1a53a2addc8030fea20043f695baa3f347bc905846723f1572e05580a90485572602380d2ab8f004c00a80f4ab8b04cc1cf831aab87018c22e55c18d0e0ac2adfc303275956f605a8242ab774ae414755b9950a051c54b55b7988e15e460e55b58af62fc2ad9c01b08b956c634382ae90cf06b438d814724d6))) (q (ReplayFast.packedGroup 6 0x41762a394ca9f5b0a5c0d14ec98baa4de2762d37506453ac690d8b949d3b4f5c1d7878f0e6d3a2e5d48ae29d0f1854a65410580825afa07fc0ff042a0412437c3f902ce21ba73ac4c70fa539be25295549c9b1e2c93c4e359a122b3c6ca4e238bce17cc39b42138786084a700c81d163137c612b83e5255d377e15680b12b79373606d86b328ba25926dbc7490eed366612493489b03197c33385fe853f0a7c65a4d65aa9e090a6a0cf8f056e3eb2678c2c91efd335630a8609234d328629485411fd931ae2f885e90cdd30de136968692b319aca4448b78e920dba457d3830409141e04b81a084ff3e8c8a690dd05723f7a111c22304fd102e20585070135164e1ff83fd1b31102e1ff83fd0816141c71a8d9919a9141e6b280bb058e526c6ce8e748817359416282b71cea36746e6439789be53aa187c10f290d0c26038804128fa057c0f48838830f41742a1852d23d5029612782511471028e6c082630612102c7378419007a1854283830f194222bc74e80a319e2164c06f809f072e256c45b92fc814722bc74e830f1942141c2058e6f0c2a00f420c830904c631ac2e580bb098e3b14162895b1c9a236c4728849116e045403d95cd030a0934a858d41072e061c41180a5014621ca45bc051083e0a4c6db48afaa0e377c15d82b91d8a12ec678430f8bae0c3c74585d50902527a187c309115e107c02b80e3061e141c2058e6f0c2a3afc75088db11ba224444782810cae0de471148af8916175c2c98cf102221bcc27f45938612186416382b905863b146ef8e4d0f8e1b9407c4507881639bc2318507194237c47458467052e038a283c4630baa175c23a846901c65c4c745440b898233c4163895886130c246ef82bb057222ba184cec90c26541c74e88b71d6200e41a5830919e20b1c04f8ec5081639bc2a693472995102e341834b00720e5c205861304c63a1ca838e9d083a228c411859312ce36dc02b80510a0d164e1c7839d06223802184cec91d620d2c1cb88b72a0e3a7420e840b0c2602b4184953b1c025894451859306221894974838f186e36dab12c34b0072184c743553b815a0d2c01c95071d3a1074205861304c60e7415982ad0ce217c416f8db725d2249c74352e98baa175c187863101c63a2c23d8458861302b47648eb1069600e445b86131cde15341848e01073a310497443099d623b242a6834b00720e5c205861306124ba6762934712c10c261a580390c2631041c783089d633b2445b96a301c654ec3418d410c2622ac3cc84c719e212fc737971b25d2533c75852e98a6a532c9749624ae370d0471153b78c264edcb12553b916e350476282c72a755a8e6a0864701be54ee678926b815a07f44aec115273922de72682c3058a22be67884c71d8922ae30b86e70d550e5e08f811d072d102e37d86f9072f3804a7c8eb0869b203434b96a302a5088608f853904331be428a421386f20c0c3bf88090e3222bc4558969069a1eac10988c305760e5a109c7190efe20241818379115e25a43d587ad0e7e25743b488ab24d614fc09d82190426102c459955728d2059411088b70d962fc447982fb15b9084e1bc8303042522be45788bf2a755c661f092b2ae2f1d1c2b0571588061b0c40357138c6e1162b7cc5c1275507160e296f8ada300fcb68571182ee4adab7fd6ff0f5534867258e370a923482b87c8e708855c36431970b94be1f5ab84c141171512ae3c885ff0956169ab83c7030e0a5192b81c1c7266e1484b815705838e5c0e3ca83aeae03096c20b56ff92ea235c39c56fd8c6e51b2b7dc9630ed157e6afc8bfcadd317342e78e611cce335c09285170cf25b22212c4250c3a5ba2b7cc1c1004d4d8e9309362a66f071c99b56f78b9a30f23c8c78d0f2217fab7ac0490ced5bce00c802502b5327e00a8c9eade318d43a585feaddf174461356d78ba21734b6b56ed91f224842db56eb9106245ab74c6810bfd5b9e41d946eadcb00dcb64885b085d5b8e36e8806adc317442e680a70cf61272b6fc5d10b9a173c628844d185d5b762e78bdb078e315ab6dd6cd2d825b3ab6cc5cd0b863062b6ad6d508615b5e47588e711ee236c24b8003085d5b56488857ead9317442e696c8ada707fc9ce56cf8b9a5b3ab68c0af004d043605595cb10720434a4356cf8f4216d2b62c5cf031614b42c096c5120e243ab66c5d10b9a19cc24a546f8ba2173ca3756cb92261602718ccf71c615b2604f8496ad8f074c2db56c58b9a173c08f8510ad87125cb60d23f12395afe0968026ad7b239c685507f80a6111232cc76708ee196228fc59b0a46147c3a593b08103020483f56bb8ce6126ab5cc02b00f15ade395872d0d81561e2008749100d198e03496b88cb7198c32d85fea4331d1c3b85149a4320a3a78ed149229611bc78e5553ad6e554cac356b98c861172b5bcf131e12119c78556b58e9e159a9e4c3a5279155e69ba831c982355e4ab98b7b0e323042ab9c7172ae55ace3868709100d5ac63a588070e1a15a2555caab07355abe3818701100d5ab612483dd0182077ab55c78b07651ea63be85ad0f515aa612893a387a61ce2963c2492745039607292c6ad4f185c33756a58e8a1d0c2ff56a38fbe1eaab50c251282e040ab4fc2970ee95a7640a87ccad371cac6d056998ab6019c22f451b8e8e159a03fc51b0b5101f603f800100f9) (q (ReplayFast.packedGroup 6 0x6ec50e81a713aa26f42e6824b138e0dd4be988d5080d26ae39889ef04de09ac13690fb224244a41aa89d52f9a4b545168387135527264e497cd13c15f4e11183fb04de09ac136837522be441c894835705a6089a1adc8cd24c223541fd80db04a225941ad8226afa32034b3e931713110d661ac892caf9b09bc1359774986f202c61b555984de09ac13683ad07561fccaac57bfa1f641f415d9112ad47088c135826d053a0f1c87d473185f2271417d85fd04de17bc01185f904da006490d8731103a2c6420b822907561aac06997cd2c0d30deb5193c6937f26c4060898c930b232c99e4223937e088c17689ea887f096c9574223937e0bc44df82ef1442204c4df97bf13fe1ac461b898504de0984135826d13320944a149641248659f405f80c1017a0b1c160869711aa26e483b90871452215446593d724ca136c4ee89c500a2558421f8222986f26fc1da8c3713ba5f441dc89eaafa30bb44df57cfaf9e0efc1eb89b0af9f27041e289acaf9b5f344e083c7138d5f361ec83bf13c55916137826b2ace4b54bba9644af9705dc28d57c9a0160ca4856492f80da191c14c4395872a0d5c1ac892eaf8f5aac1f356a9901a5aa2a50c0dd2d414bfe35892fe941309bc13694a0860f28644dc85af1411088e1838222af8b0944afe57c393de0f1c4eb4c3784de09b41d583ad046a1fd461b566f84a259babe0c3bd2cf95efe07986c5186d5ef69569464af771bb417f57b9822a034abdbc2fd01a545d613791db21960cd48ba57b58cda0a62bd9c80b0d2e1eaabd8c2b91f715e6e1379025066a3ffaa11c80b2845071e0e3979aaf5f17bc2fe87368d7f1afc17547d98fb214a429690388fb340fc2a191a28f672044b5047b18f661f643d857ad884259a43704eb588d21844018835528c23ad444457ab875e0eacbd4c68b1cf124160dd83b10fd22c622efc5df12095e9e60f8b110b623062bd2c62b0c12195aa73c03b29ce10c2bd1ca150ad6282232dc4210f1e1e4c32d51e98a8214ac8f457a18a7a14ec29391ecaf3f16bc2d98c5caf3b092c1248a5caf3709bc136879507655e661258249131d5e5e210823b01da03c40d18105033d535e40994d6af2b184421857939f8e119c7df560bac163cdabc8c4ed09fd5e2e20f8770a633206c98c561f8d665e2aa1cd61f28715e3e3fa87d0a2a311d48a8578d903a206c17f578b84ea0b72bc4c74906e121c606d88712d595e1e1ef8b18af0b0ac41d8565384b620641f08416ac6b00c4a71556387c20bfa555c7f30fa108461088aaa904f209c03d4a27849e57f250bd6352ca524d649a8dc4941b1c64bbc49fb8ff613b2211c3ab075a08a43f484168843108c21049f3aac64aba4d4d21320b214b48f44421942e26a44f98a0d0ad610844fd4a17944e285a4d4c9a9142d5e0e2939056ae535ca42a08529237527ce21089f2aeb7094c1028a058466067a4f9ca052eb627cabc0c91108595dfe3368774aefb2034b504fe190261b5a7edc3e12299108604b8420944f28342b68a26935328342b789a8994332847ed852b1fc15636296854323914e1e9c3967c8847108c50689a92b1a15ec513577b8e921dcabbcd0c122720ae47e5577781b64e9293ec0c11a1d2e6693e842c924700f430a8b9912455dd63a4836caee706ec1d55771823e59d228bc5cf0b9a145a07ec1e1049203f2bb7c01111fa1272bb6c1fd01a525663a48958a9c7538c03d576b8fe61fa43b957698b1651aaa30c63128c15d9e3b897658fe61f3a98cc66b0ee12eae1e38baaa6134c6498454238d2e508abb1d0f10666462276ecee11dba3b6abb0d0f121520cac85d4427828e1c74aba44218cda1082211c423084e5d7e0bb8562ab1b1d1cac6575d846608ac104575b884e15e42bb856b1352289cb658a16aeb31c84babd1d922860aec8654721aeae1c848775757856e0b148ab478181e61e02baac2f105614fce12993f2aaff094cabf5581ab022ffa198c331068e4c22198d755201a0cc47fe5755865e0d24857459d900e1674a9d575396fa15f454b575182ea5d3e1b8863f0ea651b2ba6c7bb2cd55d2e41c8206ae930ef4a1157478c7e1d1ca36574589a61262ba1c67d0cfe201aba0c61d0e0a1cdaaa6c3632a995cfe40a8776ae7b04dc3eb573b867e150c748573982f65afab9bc7050a455cd605880b30d1d5cce3fd87ed0eed58a6b14962b21ba180c86d57318e561cb42ff4db7903a36dab97c2532d12067ab96d72d20921504829572d8a8615148e7572b82f615926f9c8191be55ca68d1852b23555c9e82f853d20b15c9615882ad0d160ebab91c63f0e8e1182b90c1fd2b255c7e82d854523e51466211845102f6159428c85feae3b181c3159478ae3742f43ae90c09d2318547485701a48a218ab65c1772d7f1d1c2b256a3a4ea1b42ab3c7532acd59de12d9676a81f0f0c18193b9281e4eb29a2c62b26895a1e0c994b2a8e70144a3944e189c2495ab12c64310c60a3aadec01b002a510aaaac4df0cc5553e05b868d056154eeb59852291db5b2c4764939927252caa4dc5e91bd551762f985eb0cdd4de626f845ca693188439b5347801a052a98cc335068e0d2c8135309a6120ccc1a2917aa613414c1969034a60b1d2498d52fd84a20f440609318a5d34c1407f51eb87764c228a6c81d2e012de62f485f70e6d2db65b683b916f1) (ReplayFast.packedGroup 6 0x39417d8a2081cb2664090822301ca0d6c51489ff07c6277414e932926e6123c44d956d11824fa450c435b82420ed411189e713de0f8c4eb829d26524dcc247889b2ada23049f389e881cb0d6c09083b5044627ac4ff880d266259f446a88cd10aa232c9308903267a0394015826b04de273cab38a15087a5184be68889144a211c2ba94b286b704841da822307f627ac4ff880d0ba21adc998967d11aa233446788cb24c225549bb93730d32277450481c70ef62864160892d278e16441ad541188ca3f8a9e7c2fb07e14e5e09083e507be088c5149385a5a627720cec9d903394a162e181bd25094e0e30c8736a667185c355466580ce4cca32ec6650cba17fa458c5b111614d96060932ea6ab45d4103528584aa4a128bcc25325120812890d121213e0aec8bc533fa1a20cdc84f531781e2009a970c0c50196276294ec56127661d2c18f526f80d6009a92cc7fb0fda1dc242bc24d00ea215cb015251809250d2300c60128c135660168d58a47718ecb485239906a518a91bc29305d51086210972ea4471084b984105884204126c0c4211b01485e21096d089571084255479188421e428f4c4212de1071621081c4915f1084457517588424e0a8a0c4212cd144fe21096a4a27b1084b44509188424cfa82ec4212d6d3f862109612818f10840634fa18842577a041c4210105007e210801e8d8310843604f93884250ca074c42101d1343e2109354988710849284a7d88424a72516c421272d1ae621086b8942f108490b49ed884249ba107c421041d2796210925893c3108491c49d9884248da4eac4212475009e21080268bff10842ff46758cea2e524e1c0250032057a1cdc26f04d60e6c4e549c185760b1c7c949bd82c206824ddcf79058241da4dad0fd05723e724d9c26d2c9526c63a39488935b2034be049ab8a7a47a2491c52f124526963598fe086630ed4198442d806e10b24c7c0692c49260e30494c281df03bc9b245fb8bfa17ea4b4c7892af92316308905c8383182467b408182e6020203fc1c100fd22763a1969a90cf02b49e4480188420b4411192e08143173405047af86f2219a3cfc40514f917ee3a685fa8e6311bcab246b58a8a58e2130c63d10010846306869a824309b41118731053a048413041b3836a4f3a090c731077e088c14e86b501ee0844135826d019e3dec50b81b309e613f425984bf2b5658dc09082c30c2a3e9408b8edd08d2586a090c2110242171ca0f81bd03961e642fe826f004a09b48439091212a242429190928e6309bc136812124aa277235ac6b507721cc435a83bf13851ad6137826d0242495439886b513ad1cc617d8211024237c416a46b58796270234cc29d0445141601284f9803205821cdd2d513490d66359964084230844137826d024249541abc223053a277216ac22304ef0b4417f421184de09b4090925513ba09b410883c504c3422c137912122520c9c4e2421184de09b409092552f9e09b4845826f224244a419389ac836709b4b2490988243088c137802304c209b400c8731135626f416a821106b213e40698f7b06ae27ac4ee8589101a5f4414e96a30efe2334467912121163e8493088bf12aa00d49b9941107361eac4c189b5043604840d98b33093e0b6c13b913f0d6a5dba27cc2d50446277414e82fd137a26ac2f785f904da1aac8a3869714410d662f785f90a0a09b44de822306b20a7410889ab0e620b44b0391470176033c3cf82ff09f613c437984c12b56451489d913d08ce2794998899086b30b544ee421185aa277410889bd044609b414e914306b2130c8a3435984da26f4111829d211609bc89081cb135617f40128f7b0d3207fc80d811d0666132c9c2913b2c5a4502108c2d5137a26ac3988223004609b400c8359136626c414e877f27be26ec10897b71ef508463bf880d2e9208449ac435985aa26f44d58731044613e44eb829d035a0d6227cc2d5137a26ac111826d262e2354466886b24c222fca0884f90f5e0b047bd82bb03c2432c26589db0f63150c86147af844626ac98b88cd119e22fca08895504960b544de826f004600643d88713113a1ebc06989bf2446270244ec9bd13561ec438982d522ea27023d7c9ab137a4d643ef82d504de17bc2fc826d05fa1aac4ef9607219e45e4af7810f066a191c2658c9289f30b544de82230bde17e4136937313b213e48a384f10d5513e616a89ab004609b400c86971ef6277c27c80d286b3504446388c5117e21ac44e89692d5a508c4c789ed09f24dcc4f342d584de09b41d581bb038e26ac16a835786ae26e216ac26f04da0eac0dd835901760b544d5880d034e26f468789b886b32754137826d075606ec4de85ef004617e400c80d30a0a581a1abc5b114310b56137826d0756069c0dd9559038e26f44d5873104460fec011826b003227a44e589b30b9a16c416a898f01a65e6406088711f320d5c7d942d58e6209bc13683ab037626cc4d581c713d216c42e6955913960eb43bd89bd04d6275426397bf137a26ac398826d05aa451c34b82fd13d90b563988223137a26ac1fd826f05aa0bf44f6880b0d2e1ebc8bc835912d127564de85ef0bf209b46219606937b26ac398826f04da0f4c1ee97c32ee626ca4d5c73104de09b44f789ab07720f444f19773137926ae111873113de09bc13689ab053a278c0e383ab2ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x533c4d085271d792686a6785ab2a0a4afc19385271bfd09062e985ad172228644cd81fd048208fc3f782390ffa0fa45fd89a107020dd41c18adb1776316c1b7837125e60e7418a82751a1e02e42548d812f152686a67899f8a4e387a4cec53d1d79266e11c85ab0462082c2e9899f133a130425a8e39133639024cec99d133e140c1ec89a10b5a2e2a4d0c5d31721267e4ce85ab046208e410494cf0416391c4cf84b5098e389c1628d7a933f174c62e83d91721140e2ea85d318ae31742818c48933b16ac118823904161fdc3f78e749337162c2978c3c93330bc41564995932a2664a838c691bce363a4ccce27058e264a4cbce411bfa07f41998d34932b33f465c8ceb0576162c66149939aea162c6bd49918baa174ca6794f92ce638d24c6c2c11b1d142e1188239040e142c09d80de93173af41a58d7a931326246a78d09066a34524c4cacf1c160ccc6ca4307860e2e5a375c6eb2dc5261e7fc893585724572352c69f0d4a17fa481c6a10d5244fa461c57b1865226e0fb862c91134f4c0958b0d260a057a34cc12b2e4117d649a8d0a8a0b4a740bd856286af491c99b430795e216c45c840e581ca271216ac4f105fd0b4e16d87df26a5077e3bd83b2838f19ac3ba40e586ae03920c7cf7f1f960cd47d840e581ca0c1c090826f05aa063c1f281c722da43042fa83331112077a0e3c0e504de071c444979b066e0d2c84e41c78bde17e43558504831f0484072830700460064069818f07c217d416989bf038e3dfa2fac26d2ef1063e011801901a60c1c072818f0bde17e435585f5238a0b047e545f58bde17e435580230032034c282c0e5038e26ca169c699031d09de1a5902482cf1e24a9540e584ee059c0728121076a088c137802304d609b400c82d306a65dd41b6836b14561fcc11983b3139206cc44d8a1b269a034a169c277024217bc01185f9003214141bb8381139617d44e483df07c2034c35582d28beb14141bb89d1030a0c1c090822304de09b414e889b1186542c1958343202d141613b8307044609bc13685f5130e2624282890313a12626111826f04da240c4d04987844609bc13689d312070c0c14e88c30682421a282c22305a20bfc2fa838f060e240cb4f812107ca14140d0489b82ce0c1c09083b504460a74169927711861a4444d83412459240e11182d105fe04849cb83ee918f49849d748c18e8e1dca2fac22305a2048417f84130bea5e1c9cb89de8beb088c16882ff024217bc01185f90032034c16986ab07c22772169c26f04da0b4c1a0832b1efa0e6e84382c121590b4e18388c305a60ae41aec2c121ed0b4e183826f118e3ee213bc1670242088c137826d06ba0e0c1bc83850736104c13b871906820cac1a190871ffa0a7444485f505a63df406089ae84ef0d741bc8385060e088c461829d0bea274413b8379070a268413582991182025c32789cc8beb09bc135826d06da4b541b587f32b3a268a13bc7570bea17bc13b866e918f0c1c1948327201a22247c848c384de09b4893832721352306137918d064e43d2444c12100460064bb6435d860e0484137802304da00641ae916d21825de419980d303fa411a1aec223060e048416882ff031e0a7420985ef004617e400c8719038e0b4c0698f7f136626fc1f086aa85a70484bc383e513c5071e183818f024209bc011801905720cd41a58fb12eda5e6a0c7c26f04da447c84483352271059e09083b504460fec137826b04da266c3598167133a203c0c789970b9a071c4c5836d06d61cec3f98233076626343c181b5281a4d4a0e3c18f132e266c0b3899d101e088c359830702420ed4168802304da00641bc873f29aa263417f83df07c2034c506899e831f059c4ce81c7131a09bc13582d3130e063c4c595670aea2652169c22304de09ac13692d513160de44cc4167860e009400c97cd1316059c0e3898d031e5dac3ba8297034205840d081210bfa0094129820124ba5ef20c7c303044609bc136898706ee240a0b3c99711121734be6898b060e04841da822307f609bc136976b0eea28243368297131a264418193b9036a230c46388b31182261c1bb816706ba3c9488f82d3031e089a460c25324ba264c2b5899491135f344c5830711120a5c46089892ed626da4c4c989060e009400c898702b20504bcd9046936f088c137826d10ba0ecc4c689998606240e14e911e91835f344c5802500320ddc4de898691131dd4183c30706af13c407243078bf2048463f822305a217bc00c82772f5e19dc17f81210f9203942fe826f004a008c00c83e107ca034c1ab816109a2127c291830721b22224199833f22cd2226909905886b7497c3a38da886af088c507899313b636644db427789de03920efc26f201a40d4193904681cb09dc1ab81df01ca04841118a2913720f7c9c2435783be048413b83e5137109de11180e50d9209da0efc99901ca077c124822301b60304080884f24c20d5c93b41df81ca077c1ad82490446071c3648121076a03049b3885110ca222450e89c727a2284a444c12104460b44ab1435b8d92048411182d12ac6267a0efc0e5038e088c3599777101604841da8223132e1df42d88697271d03964cc835b01ca088c09083b513ba26e406081c704924d9c50c8851035e219418381de86b72664072822313fe26e414e824901824dcc9a0936681cb) (q (ReplayFast.packedGroup 6 0x1fdc20f827506e22c3418e869f1abe1f241ce8dc929e2187415d8e2c8fef12442fd8ded0fee1864383814b01461cdc3e4869e8fef12442fd8ded0296028c0958a11288238b46af82c7199d17ee24885fb065a357a2fdc5fb066612446af45cb88da172a34cc46b0b9517ee24885fb1a3a124434c8d5e8fcf004c9d34783829612f40514699866a052c0518c9b092238ca2fdc4911c1d143651983751469124624887830296028c34c8d95067a358c100850d02561fbc3fe85fa8eb7010404b8c228d3312443c1850d0256052c05187ef0ffa0d0419c8e59040217ee3b985d3847e175411887f68a1b174c2fd8e0a89231ff411f850d06e21244149841e8a1b124420f86190296028ca5e823f0baa08c42eb875b0d3e067c3e4869925c60a542868d3b1a1234bc63b83270aa2064c23687e71a291436248841f0eb61a6414a814b01461a7c3e48231047e067c30c94bd0baa0cfc1948d7b0a1a31f46ad82110aa211b43f3cdbf0cda2b0234ccd0d067e354a248c14b01461a6434f87830f921f9c19f83270922345430c94f08fcf1a6434f814b01461e0c3e48d090652356c38387ef0ffa1ccc9c187768f071e0c6ca83431a111e0e19f83411a9d1a663fe823f04ea0dc43ad87ef0ee61ff411f827506e21d6c2e9814b014608c43c1882b1b2a356c19e812b1ac608043f38698920301040b046998eb6174c6ad8d95067a358c9da839d1aae04ac18f85f7153e1a641f08cb911562632415c14b014608fc2ea823106820ce47058e59025608043fbd3ff0fcf058402081a28f071ff411f827506e21d6c2e9814b014604ec06f87830682340cad38e0a8f0704ec06f814b014632e4ad38d5a8eb7052c0518b0d1936280c6ad83251ac51c9e91f890712a51a7e34f87271a3a0ce46914727867e0d14707469f9abe342419d8d628bf70d046ad45d386560c9c6ca45cb8aa208e4a4594308b7f1854a4c459186ee2e9a2c7c615064e2f522c6c04102b1155623684651921142e2ea85d72e25137623585d50bae397c23b949f1921124e01d8b9902a108e62a890d484335aec0078218842b184c19a872682d720bc01d8d4c829705ac0a58239092617549ff809709b9052e0a5816d8fde1ff43bb414b829608fc1188297034605b40ae8214892708fc2ea823103464ffa11cc16b188d08561088d1d032631da108c18b031a322a0b6cad102d7149c0b594bd105605aca5e86210a7e34ec0248677090a130406f8cea82d71fbc3fb85ab02da1f34259816a82db052c108816d189108462e9979f042216b459542118ba65e7c592416b82d608e410894cf0a7a353c2a48214847314c42978215897e39f2108cebd0a8e12fc734416b829605ac58d87f70fde16ac0b68c490fa20ed435386910ba6175c6138c3d188a163c2c886b104224cac5f84211842205b462487f70fde16ac3e883e117ae1a9c62283b5273e0bb45a4421185f229aa0b6c14b1636174c6f1416b82963aac5c5816d19ca2c6c060816b14d505b66ba834b066a34d4aea8dfc82d7175461c85d7184e052c58d84c709fa339460681d3087a037cb898e808297124c5c5814b02d61554755850b0686386a0b5c14b0a1616ac11c8231042a081ca5e816b0a66152474c84b91cd105ae2d582390462085410384c702da052c28585ab047208c410a8207019e02ec4cd83b50396174c2eb8a6b184e30f462485bf07c60f944908bd717e224fc3c181b5285205ac6ba8d8f1d2e12e433882111ad105b62d5823904620854103899b02960ed43cc8b791d2e35d475382bb17163764a8e89968297052c249850b0ba62e2c61e858b02da26444c544938a7e142a0b6c14b091e52f44c9414b8a1614fc2e98c3d0296142c2d582390462085410380cf1336163c2c8816b876a29ac5c58c49067e0ccc1f183e517ae2fc41cc825127ba101a0a5c50b0072098c20e85ab047208c410a8207019e0344064899b039617542e585d30bae29ac5c58c27187a30e419f858b092616442c68bf10eb605a40b6816b15ea052a2c6c5d51872174c61e83df17ae503c5db85fb2576387a2a9c0dd0d624ce2285c5ab047208c410a82070ba6142c2a98d3b1a1216344948d348b1b541c25d8d110576352a2aac2150b5608e411884b5040d154e28582150baa174ca7c967313122e2a285c2150baa174c2938d3b2ce614f46a745038c224bb4aa844dd8baa588c17bc571187109063b993fe842b09045c58241133608545f883df0ba630f40fe94cf132a137409d85030aa622ac2c582f68a072f5c624823f0fde1ff42fb8b7912321dcc1b78c4704262eda17bc5ab01be142c25b8ce4842b174c1208c3d133607f4a67899509ba31243be85d51872175c613813b076a172c1fa880d0a06311434f85530b1a15543ad8a6b05ee2d2435b82148eb70fd406e96a904a2344a2a9cceb1156037a281c3f5132a172c358821519d635ec06f82b911561a0c6ed44dd8482174c61e85d7184e533c4cd81fd076a16ac3fb87ef07c60f945eb8bf10f06140c3e686910d4e31149ef966f16920bbc53542158b1615442a9892d0fce23344808739042a1372281c7c7132909061208527299e266c0fe8ceb0a7a3af43e3875b1d750906a67899b03fa04ec1208503172e33ac06f8e1f133a533c9c18d7b0e0e0c9c6ff4241a99e266c2e985ad17221c7412083df133e) (ReplayFast.packedGroup 6 0x385e1ee8abc9b2b064c6ca4e0f9e5e464423491929c173b7c7de84691f7d2bd60338af49c0f02c407a4dff88e246426eccdd90ece1d848ef4dfd84a608126f6cded239611ac8e34ded88ca11c48e84de7aa7e543c7a784671ea9378e78e8de322a23c7a6f1c46708d23c826efd13f0ee1376eb1f8fc69bb3467c3ae919a9b9302b4bd582ac9b5302ac0694d9f9a961aaa6cac18d1df1363e822853f237d35eeaf98f2e9aeb09d4091824313c226226b7c8150f9d35a68e291bf0a9641126b2c235045a0822694c7f30fd21dc2581cd651a522c0a6b2c3d307a22c4a0fcc1f903da090a6b1cd6307a60f445904d6397ea0f745824d598a86062ca4b94e711ca00344248d589abf0cfca254d5b8306090a6abc62b221d354e12988b89a9f467c1a590369a9b18a46914d4ba27e18ba69dc03f290e4f344ec89b89a6b1ef44c64d2f8a9e4352694c3dd17cd348e30394789a3b433423a8f069a2b56947c94d1386864342688c66b10364a444ac8d0d8f060a3a684d4890eea187489f4d03a2ea090a67ec12b004d33ae0898107048533966728f8f0c063e32672c6090c1e3fd266fc2550376081a66cd503063a05e464b4ccf902a330e4f287cc99732e145788b930d624c0a477c9d911dd326e1bc8ba697db5d4c5ca4ba98172009a554cba915523a2a5dacbed06f62ed264bd78906e218d43374c918ff2169a49ec613127932362c585db0bba527433c850e991727542b14c858d0655aa63ec9130afd31de3a3958e97ab23a418f492b97aa24ac7f282b922a524ae15d82c71f4921662b98c56895b1a2425647278f22169a0a8c11f03a600cc393885902a1179692287db295108663058673083a162c37c892b0bca23dc416821898d32df42b88b8e98873dfc85d81d31ffd2f567c290e30582423a5e4d0951f160b048774bbb83862e660df8026970f1dcc3a1831e95eb157c9ca4acf87c22b06aa79490946b10040ba824294671d24336973e81cf03b407384fe945b524452f4a2b880605dc12989951172066c046917494534c2499f9000944b0e749224a218a76160250ec177033d286e40082ea94330b7caa74a1589be4b8a509c06500c2090a508c53f1505283e029846f141d1e76302879c941f0624016807a941b55242904a098042057a501c95313df0794121417b8aca4a3c0bd815e93db01044e349eb93d627b4835854720ad27b6297853120bd27aeaff906e93d31e2c1f087d093cf19b49fd49e3816a090a4efc7490ee1277612b81bb07be08124edc61d07222de438087030dd61aaa4ebc7470eed274e5b983e116d527464e8819303163ffa4e8cf05031a3bca4e7c72f0cca1c0438186e08ccb2f2439740a3814619924e6c0a324751bae05186ea9397028cbd649c9814655e24e3c0a32a212716051974a937f028cba1459d814616724dec0a32a7526e605193f28843028c21049b7814655324d9c0a31ac926be0518dde9347028c76249a181465c52086c0a302190c260518308933f028cb02499d81465ac24cdc0a32505265e051968e932b028c89e49938146572a4c8c0a32d65263605196ae9317028cb494989814645224bfc0a32b0d254e051947c9073028c41c493f814651c2370c0a30dc123a6051937490bf028c9f2483d8146310a403c0a327ed1ff60518a2c8fef028c93947ef814623a23c1c0a3257118be05189ec8baf028c31745d58146492a2aac0a3107901c605180708a17028c40342438146090a26ec2532cfd10f6a2b84af0fb5107e89f87728483028c0f295108423028c332845c82db028c13587b50f7a1a8495c85fe829700d40198ffe81c7553c3ed40df8e0e381a051c0df014611940b682110916142a051c0df0146038c2388241083e052c6b7424192fe08420a5c93f01bd028e108814b0146175ca75843d19be130c1208e94887b052c26280a2883f037c214885f0a52254a120c2110bae53ac1638d6e81bf1e0c06f885f1cfa1fbc3fe824101c61dbc3ae8c468483037c42f8211083e17542eb94eb1cbe122c1208b870bae10f4613423f8c62249a06fc14b01461e0c06f84c519b108c60ff815c81bf08c406f8783297a39a42eb821129d6397c2a8841f0baa2e3a118c41f0f0632142ea94bd1cd2175c108816d29d6397c2a88b8682db1e0c10885d501c613740b693ff012e588a108c2110aaa262420f87831d423242108c211032608fc11881a30fed2626108823f046231f40d181930fed254ea5e8e84927f107c74845558f061552188c6ff062124a62b68b8e90bf321442f8e7d1a9e14a4a678ebc90bf32142a0852b10be34a2285c41f16f9090620f8b7a842308fc3f785d504621ff464589290276066c1088463252611b43bb850b1c2d0846118823f125204ec0cd8c8b1abe0844017841f127e21143cd82411c3e047c296814e84831fbc2ea87fd297a090249fc02f092252cc6cf49299a3a052c0518d5f047e1fbc2ea82310ffa068c9ff87731936383c0a580a305860b1466784cf1c5920ae33085fe8fef107c54b45fb8be61cd22aac55508c61374071850b192e11cc72f45d3805e174ca0544dd88c611c426e45d3a4d212460178c8c883f124420f8e330ba6383c1a38d5e8ba7124420f8e331abe0d2c68e814b01461ff43f785fb1bda1dcc100812b0ba51a7e01082b2883f12442fd8ded0296028c11f87fd0e0e))) (q (ReplayFast.packedGroup 6 0x203c9d3531f82f24c7a4f4c81913d1502e01e940a8d4b56ac35240ef82e603ba241c4832df91e36243965680ff1e3403f55ab85fa03929c3c5eb0a4522a60488089012a039401346a38d461a7417e80e50bfd1e0e13a8782814322a40504871849221c293ec249270d109e1ed84269d3b06ec74e434d87a60d32086c01b02191ebe1e087ae920b0f7c48249b787a249f228fc401136d04d609a851eab4f094cb464347868a0d1c823538f8a764e3a745ce8b2e4d4b3e17e80e5259d4e3e2a0938e87ab569cad583cf07aa2bc299ac36f2b3227828f6d33504d60daa82bc53320ae47b2ad5cb7307b62c1aad3cb2b18020f345cb559d86d60dc41378e7ca12356648484be597ca0dd4aeb558788da46822c8c5912afb55f454b8375154d55f61bd838116bd2a86a22837507022a82abccae106f62f02ab9d2230ee555ae099824285ef0bdc62352c9824203a2727c0210386393a8fcc17727621ffc4ce43bd98922f5c1de8bf098e75944b118c732592318c623957323f1084e5a98b3516a22cc41098b36aacf2adc2b98bf6a7cb2a142b98b22a5b327542b252cf8d724f92528d2cf14a24b644f55565900e26f2ab1c7472e7d3b26764850aaab3205c3e95551a27e377c3da850aaa9b0e8418e40c5818a032c013553f931a4e2aa9dc78b284554ae3c4850aaa531fd43e9440990221022998c7f3266141aebe383f08f07048c3c1489d88021d244e58da1113a1ee439686b920d554764e6923a99bf337c1f44e698242082c106804122e9114622884531cd1544e0e285a2992308dc6484f1b85723c6a84acf8b057a4252a88c2c3056e3ea20a8c53302a1543e11980b913c135166ce8d44aa170f1457654f99c1a371c15b8d5c95d70ee41e88aeaa2533eec85882b92251450e1d881bf17aa0eb26e5d1431fa20ae4865429f853e026a6b0c61d29f135166b08cd10572372a328c6071a8a1942329c6531249541e18f94a29ab71fdc6ad54f9931a1cba4cec99d2d6a17faa78c03b1ec552ee8958fbd057242ca9d0c3ff048545169d082c527420aec8a24f239e463c52573c02f15cd43f6033817708c143ee87e9082a0ef41dc15d82c521f53c8ea5d8f22a9cf44a485882bb233926d64da9082a9ab00f4b8e54cf85760b1c7d54f01a99e3c0415f8f06a99f0aec1628f1aa7434e8484b4bb1960606ec5d84d41ac0e350415e82c32131531e16382c9218952f685a82c71f7d4bc62f392f0a78f4f1c7f054bb856e3d12a12d4610a9e0d4ca125077a0ee0afc83e54b3a26e0adc8ce50fda1fa0adc88954a593b2009c038819ea93f1a2c15754999dbe3c141638f36a92f0b0c7e45481858a51f61638fbaa8f30b1c8d454719f1a0b0484b4e35855a38d44d75433ac8e50cc160965ea8673dfc15d8f9e978f05dc3aa4211a5062f1c1ff89cd178e0e8c10854258c6a1d525f3c5f105612f1e15782ad0be256ca5d8cbb117ce0f1c5e35423902e1f3a5d8c3d307722f42563cbb1158e2a841be8ab096170f2c1eb83d91615060e3a3818297d30c4c1f44bb1a98e0dec1c38bb096732ce49b98be8a823093451f540f831a064c77a540d993e2e228bec47308da45f299ace7d06dd3a9e73e933496ef2ddc75353f780925a2a9f9c0b52a254fa61ce831d0bee38120b5c54d02d54f9e2ac850aa7cb1a3c2ff53d1816a0aca28cd4810a3250929e3c04503414e9e4048c60a72f184430a960d21ed4e564c687349db318643dc89968f1f0ecc3c78ed8a71f3a2c83752c9a592311a9c2c38306ea2be29bbcb0915da0de457b4d978d0603e46cb913f0f861dca9bac6172d4e59ac3e187bb132d4d4e057868ea67f1fec3f687728f271e3c3c98d80a67b5cf443153398ffe08f42b353318d1e47a2984c7f32611387e70f89aea2971d7c8a5532d8f8e1874994c9bf0d554b9697287710e920a3a941c68b25054c263478e7ca5db557456e52bf825e2f5295dc7952a514ae631680ad07be0ab24ebc81d13ad4a7635486a11cf938d600d8e34a5070e9415752738bce2622934d2e324975c043eb49df903a277a91dc0a308bd48b601080f4a3a3263439a85e70ea9454e12a8206a2a31e0c4c45149a94a0c7a89ec18b1e6d443ea5d822d2af617c44c450d99cfa142a869d0c1213a0cdc7ff4fd99fb257b423a95f6a15b17cc9564e59a17e3964822506b902a25fa7eccfd91fba11bc7715059a48e141282bc54913d529464f5854d259d16465b98591156d28de52d8a3706f6294233fc67f0f1e17fa764cec90e9e17fa64dca9706fe2d7a523cc9b17fd22c640488b0948b291c518837b14893e967d28fd908d63f727d2c47128213e167c290d308d6436a7c2c47108ca438278fcbf1156e15bc5fb4ed79dae01ea27ac4f525c53c7699683b31db31e4c2ff4ec582ba096c4a94ebd8326063477e4b7796ee063476c4ebb93223aae40392ac9d4f2ddc76f4e998eba3f1a74bc2030c593a561d181eb07d93a2e2a185450a7e47ba742c9cd08b93a061f383f10f862f54b554e7d8ea21d342ff4e7585a2088c20182a5074627641214e698f22397e0e285a68d131a242854e59866645aa723d0b3217a119c85a49c584a62712720c47708d63b9271cc6830bfd38d601081829c67142c1d988e90ea938b642f81f303ce356a713c3a3016a310270fc3a30485386e3dd87c30a152f965d0837917c9) (q (ReplayFast.packedGroup 6 0xeac386954ab00306f42d157ff965616b459257fd89665e42bfdc7f30ff63b22bfcc20b0372343abfad7f514bd4a8e10692a312315fde17b9622afeb524492257f3a18e58ec8454835906a5182bf8c7f30ff61ffc76453a1a7420c7abf7cc110e662c0cbd385c923b528b65169456afdb27342ff57eba19640040e98f80afd3079c944469f9636030453543a98d160ea434f89a2afcb1e442d457db84024b325dcd7e52fb60e0c1ba8bb8afcf00c402894e2afcb5f6c5d2837917e55f8e5be8c1d07062f8abf0c7610ece3fdabefc3f118755f763798298948f53342d4437d948e2e545b9837d16bd5f6e5ca8b7106fa2d72becc03b00623be25dfc9e50f9d291e523837507062efabb9ce7d26354ade4ec92b6aa132f94a8449e38162278aa84d50917295d262058ea1110d54265ad837d16dd4e7600b9508a6b355ec70f4fdd81a203244ec4e1793264e720cec0d101920672517ca2f26b12a2670b8a8914fd385e1e88e168a1b14345224ee39fba3bb42388ee29fbb11cc23b8fdcadff5d247055445803a03d482b4de79bce378c15d955295631d14bb94aa1a88a2a845588377174155e610484c50409355e3148d568f471e8c8e287a5237d48e640696fe9e4755e46004a8987a62a22780cf011e452bdeaa784d08f3f48e4223437f81821e7c57b8a7f06fe2c22ba4c2c72a2d593eb2791c2aa1f08eca8746a39a6a1ed44e686a29a475d24bec8d23156d5f661c2838117fd5f5e3c583e6afab0bc4aa75749972a2dcc1c38a969a470e0c56f4c05957a0e1460245df885e177c69155eb849228e2abec5b118b5539eaf591a899e333c4ba494e6aacf55f4ab38be2ae570c8ca2b972aafa73ce41a58ef6afa3264428e57cf94d629c42b68a76af9b428419590deaf8f5f1c1a0832b1e055f1e79683271e2d561e8b090b3066a46aa799cf332b0e3cc2b10d62118194f969f28b1092532e544948b8aa4df02e47d0926eaf872e542bd8a96af8303d403856afad5e175aaf3c69718253aaeaf38fc68abb157475544598cc6116256cd54915b15efe02489529e9311dc7a457bda3a2142a87ed0fd0919207e12d881f082d5ede57a84eca5c307f409092e0af5f18dc27657ad802a0582bcdc26d2d595e661179797847a068a3f7c26d008a02b4a1b89d90fdd4aa620992830a1543ae11692a8a12718dc91d4f89a1263e2416090eaaf170aa417555958d8a1e040799594ae7b5cf481c854523555e0e49f85fea89b39f41b84459aa921164a26863f06e15db6362976c861b047418657738e8e117abb7c36d15ea0daabb6c0f305d55d4e75e82c513a113d627a848cae97142c4e68754a13739f41b64585af0216121aecf9106ba426aba4c2bf058a4222ba1c7db14bd5cf62a08543208d5cc6343868b0bad52ce50694569b2f09b46cb5497ab26327c094812719d64e72678d4b3217d2b26678968f292e42fa562cac50d2e2b22918c41308224a0ca3d95b12462142c1b48e1eae5f0af4844540d8d2e575a083c1fd008a50340ad8107022601c2b93c0492d2d5a1634b8c1e98fb23843ae8c7ca90331242bd8c6299e35a3ca408cf0a81315ac56847298a7a5a12391c7290bba1c8a92dd40924b6136ab8ac8d312965a9274cce991f955c066f88732adfb2e542bd8b8aade337c40ae52d189b6037496856e3a8925ccc40e898d0e6d5b46aea8390ad6f02b4b59c2e32b815ab63b6876b2d595ac62d88a72ad5f1c0c3db93829e6711cc2328f32ad5b18bc4c69382ad570f64b51d6a31c255a9634b86d2ad471f7cbd9569b82660ec2b49c6972515353e6a790b0ad23415c190568f9f7642c4163919c84bb097440e841695832b042f24b99875a0ebc1528b9887772c6c5f883bb17ad5a3658f8c5ead132fc4bcf8b06a71f01ccaf85213879e31224d4d213135214fcbc14e8ba71e3a2a7fac2c31fe95a1eb0491dcacff3f7486d82c723e157562fb95d48f2f1e5c22f566997960f0c60046018aa21802b2fc52b0a8a4012b28d4d71e3d592e62b856f15c15926591856f15094f76309920e9a833dec6a05323a7ba4c8ab23d20f058e3fdab1fd63f21bd58e6b1c91ceac7f14ac86b56398a8214ac8e44a29a0ae285a198c33114511ec63d890008f2f1e5c4e656378f7a1ed486c41fb83f607bc121562d838a16a2b12c12103fa5bca78ec1bf1e39586e0fb81eb04854c263fd9308aad70c84ad2899aa0af04bcab54a5180e2057a4f5ca5113d6152c82b56138ffe1fc43b8560da08642f41999168ac0f18744df87b50d55575eaeb8c44895b1edc3c484ad09a158165e18707274304cc09793a10639580e55f8b7b02822c3aaffd2230b9154ae40c952aabef56944c646898d0a1a22ad1c3872b4557ce3dc8d28a35b18bc70d8120a34f15bc5c7499d8f8a52b236cc6d9133946868d091a708ca46b28d0c46b08e246827b6c03d1ed957be3ef93589bbf20546ef55ed902a1f42aefc22d09d9436620090d8aab7556c9ff45c58b8a0832aebcadd0ade314aa78c03729e13db601a80391ed9554640a9550abab17ac35555cb8be61492ad9c7830bfd43968729187066641926acc4731ab105b6354816cab5711b4b43536587a24d9295fc22d2f2d0436054810c915f0484457499584a62652575c3cb15d5443e11e92be85d30ba48874d158db6345291bc6c5246d5536387954ca74f) (ReplayFast.packedGroup 6 0x197c68a8d9e9aef3adc1638d7685e70bcc4f4935cb08b0b24783532b8d624caac07c7c30f76386c1738b1cafdb50e413f847527b92cfe59f8bcd181e4b4c60945fb8bce17eaaf0c4b324dd3a0612c82fd20d63a049d084f32b494db639982fd0c3a13ccaf043a7816a0e9c9b696908ad35fc42b44f298e0e60c257ecafd25662c0a785d5191e52119478557c1b06603e2aa9c92b08ca09faa58c2f907e14c0e9818c1aa1fb50e413f846912553f661a194b09a1343f468482989bc7554c6f182b91fb15e862ac97a0a1b73c2423b90daac3b2dcc1e88af0ab9f4c44175976d2b9d581e86791cd1e8a174c88955eb85de553aa71c7f30fd2581a575caeb2a1549ce9398298a563424c7abd31105313cae30292b09e173c2c79583351ead44ee5988b73172644ec5784cb999722dcaa38c2c91f194f76b0e93dd28e1533e23b846b1e154f76a67961c84e709ccb0793dc9b5f5e9c5d4857118ae36bc628530396222d045f1913b8d664c0a82ccc1b18a615c462f4a5d814a41641268a5c848f091caf54faf85763eba560d4a91582491282cc0a5156d2fd615d913a97e74ecc82c4bef80621854a714b058c0e10aa52dc245040e5762458cbf317ea296c5f788b116092f56c078bd4af1726fcbf6415983ce0562ba5c0a901e92ace4c8974a8ea31d444d04aa395462acaa0bc85d21d602e28d5d1ab066a4582616c5cf0ba230b29f1d223227e268290fc783051d43c61bb8bac827304e4114819e95371d9c54d4d138a524012684c64309192ed6128941701f52bb65768b948dcf1b9c6844b91a43e344c19e833921e1135608f853309a927564ea856282b7327cbe0815a8b5b2e2c5cb85ad17210e1e1c38bb4848308dc12045539016154a78ed3e3068d00960128f1ca61b0324986537187be4dc2a95c3fd2a554e8e40693a281d703acbc54df387c237ca174c23505d148de0799236b0871214b934cfd84de33f271cc26d1c7127f607282fd13f90e561fb8394814300ec0504e3387fe38ca66cc70719b147463f591d08a3317ac28c4d3b81ca34ea990c249264121c61fd8870a6631fec9984ed98f823b626bac26b1ae9086629882189407011450149cf8c32273a120c22904813b161fe8ec4afff5ffc58d58139636501461e57c3a6ba27a407c557d8c2e20aaa88c9430e45425689d82b91f993fa63ed87892756310273ed8130bd64ad25d4d57d1651141628282ed17524f6400a8e7c97534ffc8ed8ba9068e486c58a815c8a0b0bfc7f482df212a131c25984c3041a282462087db23b6486c73e93ff14be0244282847f05313fa626384c31fd242560ae97c29fd308349ff91db17523dc658a921a80d711fc0354e7da3b60d1ca7a921a97470d1c045921a870f0e1c5d14dcb8d622d12625d511212a372a4eac233047627521b7ce7d06dd2f667b88ff30a723fa25a5cb4b17b2313c9698c4aac6758cc783584187fa5e3c4f48819133560fe8ba820ab07b0bfcc1dc28705d52bee0608af095d70f5c57583bf15f553fea7f823b27d960e6b59850aad371a04999550f863e5a6c18e4b158256022c58a831a86df543c1b7583785c61b1ab97d12905865cbac1ac78105fd58c62a09630b0671a0cad0935c8abf157c1215831863e0c7409992a4b05f0a0c17f550b95d6542c5b249b99232022c0ba89b8aa2354446e5582b85065522be1c34723b75f0c5c54d4f8ebe1e72689d0cb0682476a1a3c347069360ac1a48d1320010d2619e833b20190d1e6a7834721820d247ff57f18fd65fc2c16c47f09d9607e48c981ea43f487c8cc467f8cfe0ec2c15c33f06720d0482958298526609e02e828eb04b543c1b551bda3821d748de582385265522c10d5dd1bb1607e90d95dd303b37645ca50fda1fa068a367c80f0d9d606e7d081a2b033121414c4ba99752218ac0bc28b06e12bb6576838714f55d8e82b831aacbf597c876852d201906e60dc80b8ae875d0c922506faec641baae2d54d2b8a4542c0ad51f040d604ea5c81bd18495fe6bfc922500d5322e0968c8aaa8b07cc0f387f69afb005caa24d059afa074c6824dbd8c0e36f2c08c1411635603e1ff831aafcb0714bf2580d80be1204b305803993e56ec96c420586120812a16d80304193ca67a883351e5147a68f493b0913350b444c927686af0d5c18e580b80c603d2c04c7b50f7a265aabed57d18c5601e3588a66aff30484bfc95a6b00b48ac4a9922d02c116664c88598b007057c094820aaff700c401d8ef2abc31ef4a13d5f70e6930fe98887d71da1309695a94b90be61c9a1d6cd632bba0eb44f54bd1846a08b41024a69984a29a45f7966f187d2c4e2bd8a8a8783509c1e095e116250f061ed83c117a15fd6866875d21a12c7658e850aa62f03b498b57a1937e590c285578f8fda5e3a62ad05713452aae3f58aaa85ef0bdc2bb856b18a959a6205847308e2328a9f5c6b302a501fe03f831aa7cf5e5430893ea83eb07d40f4824297535fd43eb4a09802a282258ec7830d8d1666960859927ce51924eac0b913a9113e22784e709be2ea258ac70f27e128f658e8b05147a59bc58a554b83a23fba626cbf5189a30a4b378a6ea8cb264495a470daf421c32414c82928c94a8eb3483cf076e2f82909c253254548163f597faa3df484c5f849ab8fae4ffa1d6d49114be0eb2386c9ab23de14a490243ad875a)))) (q (q (ReplayFast.packedGroup 6 0x49a4c1340f18bd613bc9868c3f1bc603c44fd81bd0b4e600410387e90fea51924fdc51d0e1a2cfa078c5ef0bce4ecc147801301e227ecac24c3fa62230fc922898e824f1aa40935531ab2a0bfa958d54927fd27c6b378c26824f1bb434886170c3a187c26384b305fe1dd4093829905be0b9c14282e513e217bc9588a2b2b6d27c614c8283050a1dd42f785e709de123494c843b14562a34bbc94bb2b6a548c2a08813184e496c53541278dda0bfc25984c3098e187430b87750c3e1a441488127041a13741da83e90376081c11695b709de54c498f8a8d2b6a3a2c4f89522824f17bc09380852b21049e020861d0c2e1dd4a57815f286a026409384810ac64ffaaccc0851a1d54c645485052a6206e2ac8c1971329435e1ea8dd89a27435c2a18d12a1af435c29690028db7205c30c87b50d3a1b6c69a9782a78b491ca0c93c4aae70a6430c865f2f3554a668793fea9e35a4419080211ea5060e4bf8182a9630c0c6f7485781b61acc42b547988b24eca789cee318760b0c15e8f1308ee425a9e4c47f27f54de63158218a6074c0c859536d80e205644d95303a8f23ef21b6d59906da1c1c2ff4f65a79260e27b1cf651eea0aec7b149a59eda53c235dc6bb13494c0640a89030d4255ca970cb9307022b72917c08105fa57e26e3cccb1aba0ae46e346658c3219928dbd22f234a14a48db52c98fda54a2958c4ff09da3d5e6d88f569c4f25a43ed83ee9567185c6a596a68ddf18dc23f93788dbf1bbc36f8598945b15246aa49eb810a21724c8c6c5145a56c49ec84bf07c6005401081610f9728b437687c70f964ac46ce8a2d0f8e1f2c1368c0f1c36264448189eb09de5fda4c8ca2d1c4e1f2c98087c30f761a0c6ce826d181e386c86c899112062acc010878127b14ac636297c309e60bfa4c8c9911d921492516c4f101f128365068a2ca4df171c10652578dda36d28bec5411d213d4e02c80f49e3711542b34ba188e63c6a517ca69189a28bc51e43f987f20fd45d04f1b88ca3d4a517c8b10b621df45174edd9dba3c4eb1982c31e351386a6784e11e2544ee95084d09e1701e49208dc49d3b2a5c1278b729d03241c288468b8d160ac2398c54f0e61383e7508f069c17179c2f591489adf2f8c1e88b10997359ac07c867e98271e84609463b8c761f6a607c7c30f761a84764463b8c76585a4f8d66d184d222604095b68eab020427e95b681c7038c95d473192564f7439894388e4f454c1f8470988da47ea270c46d21c109664b4966b0e4d032e31582808127156431f87090ea9020604997991972096404080cb1c1e44ea0f4cd0f033d020665c913b02aa055c785829301260bbc17e810b09fa27c409081e90c32222474e917d0cbe5ab4040885d2cc256c4270926e83d307a44f881211972495c89d41e99e163a04ac889f109fa44ecc218cb905f20a4c12c809303d2424cbb584c3197235bc2e194b9181e5464a9082c52f09303e0d2818505fa03dcb388e0b2c0e579c6074e0b9c16549cb1c4e8193e213f489d8f0b021632e417e945d13723a0465c812124af055c12c8081307d3a0690d8b9503ea05dc63449f189fa44ec785984319720bf410089f122fa1dac3b6932d1e161db432f861905de0bf427984d12bee495cb1f80232d5927c612c8f0b09fa32e404997e9021622e4849913b0486042c12c8cb901265fa451a8201308605540ab82f905260bbc17e8e810cce27c4bd192b11b2e5782958c4d12a9e43f24f8d76b19725fa4100984302ae061417e80f713e21344aa7984893e3365c25985a71f4252e438689f0a4e70df4564513b81260682785c0931e15383e0aa8e0e9e1732e40d084fd1e16489c42e82ef24e53c2e785885d1972489c12c82ef053226242f385f30bf61904bf74f0bab520bbc7858f3f9da20a6278cc57717293c2e17c82592b5213f492e87751d03588c1be8f329c1f4b8450187792591382e79f852b1e8d32e608b8cb904b25e5a65cc117022a0684bdf984304b2497442e8cb908fe4ac265cd7bf09fa13cc65c8e810242186412c81a302ea068458682f905de497442e90eb12a60054705936d13b6345432f876b2359382e09082fd1c1e2bf41ea951925660ab4a8583391c153a0612c81a302ea068458682ef10ba43ac4a98015296132e627984fd2f7e0be412c82ef0c8e068c0ba885d034243ac17e8953002a3a04bb1921b2e4a4f64c23950b19713a0687582590342254c00a82f905de068c0ba817110ba3c2c9ec8e809e170be41da82ef05fa3c6487e94f71e1644ea78cc2f905de0bf49814e0f8c8e5704a8c8e0f1e320c9c89d55c18c32588c32f8d412b825ab2a58c61905f20bf4a5887c120d63b643dc893f2b825e6abc2c2c71f9e11947e65763aec6022c38785f72f095c96b928d40a4e7096493996f4af7f09640d1817524ba21740d090eb2f7e0a6417789890bce17cc32097ef05323b4424682f785ee588abf7c7752e7e1cdab1fd383095a175ab18d6312c7d545e4e6845ea72f11cc2388f129e9714ac7a5517da8ba4e2a785d51922fa3c2a8b8cc3b2fdd44ae0288f2e9e3345bc793846922e1382e7059517057244b489584691e3106969cb81a4b09f0f54198984eb0a344cc85d82bb237d613e92a950ab09b1884b7a467f824219fac25c5f712316126a1c827f272e549ac23d06b07553ade30b82fd05de) (q (ReplayFast.packedGroup 6 0x23822b6c98f262111f60d08a82874b184c01794c28663017c23e8098820f42bc083888111c60cc48c08ebf074a11cc79643a5820e220447190af0662460475f829708e24632179c47328e5041e08390af1c120e948c686f30ada3ee4163918f0c2e2644040916d152a449c136868301f2426c25f84c309e60bcc8c082a11d6e2a7a54ad0af0ada5ec24c8c0e5074a4634857856d1f720b1c8c786170de6382419882b905864604893917b0d0603e425987c30f7624fc8b682971e5a2a545598991306d2a56083910500a242bc30a8463141f064cb1a456da15e045426091810c2a15b48bd84c7231e0aec89380ad171240d467b916c8adb42bc16292bc874b0cc48c0847106624604857803d020e4414304842f11ba223ca3b916c866342bc2608fb9058e12fc8c74107820e0b7c89390af2f62041c16f912725d242ba083c107245a476c083903505264634857916d0382062419f888110fe211c45d8a0f230a3b444c7931106a62a54231838b0ada36aa083c1071f7242bc16382b9231e449c7218a091c12041c7dc8331215e0b0c8bd82b9224e0b1c8c786831c860e9404097ba874b0e941d183df0822104c64f935902ea4542198d0af058e0ae48c7935d224d041e9aa8e09020e4d5c198917b292e40d48b881d5098a4622198d49706614d5e083921b039642bc083917b22e207946e49356a7871d246d0517185223cb4149918d206a45c40c4916ca6ab041c149918d030a4d5481a83312786072c8ed9171a15e00e430496652cea2204006884700f611d48b853c3820e4d5419880810526463485782911e5a599444088e31402460402384cd0c5a463c15d9126a6ab0204083917b052642bc9aa92c526af0adc8935355a4d201148c6826b1c12094c0f28a132f56009c0548a350eea3c748b6930d8ece2e52934c08102aa4e72083d0af020e020493481fd258a449c974c2bb257b131c8c75269820e48b614881a0820f45b4149918d215e0a447968107206a070419f8189110221fc42388bb141e461476883530ece0e2a083ce09020d476e1488f2ca2e313048c047d58faa0532120c7e700b2004c12081f10fed3d7e8b88f5f08e23d428b8c47308ee47ca837cec92a2d40be97497c49fe75c349ff4bbf8242205432f8667177d103e52e8100814b02942074e698e563602716c7eb2ec91da640887689c4f1e2ca9e4d63b02a0832684d5cf0f01330e2f885e92722330a142c28505fd32ce17f861f85ca0a62183c7cd060e187a639ca7d05fd3136a1792c10f0a1f3248fc91f08652d9e1dc8b66945f0acc15685f10d0e100c317461f9a521f32183c7870f0a36020adcdf105fd049e11d97b681e31bb44b384b30d52130c30e861701e2131c093861f12ce1bb40ad84ff0966049c17f87810d52130c07884c70c3a185c2f585e7052251b4aa48775060d187e17f87750bd60a64141830787e20f546ec8a2e838b55249494127824e056c30e861713f5070e2b385630fd61fcc2d389bc824f0bb437689671b6a185c2f3825b03860a64927812683871bb44b38db502b61aa4261861d01e2131c148808d010a070c12d86ed02b6259c25986a909fe130c30e86170eea03c430f85ef038a529495f95132ebe31ca0e2c77501ce13b43fd93b105ed070e12d84ff0bde17ac2f3946d09ce5d4445c94a5038a070c05a83ef17460c1c6254a2f945e2e8c5ca415b8d52056a2aec55d048528be5ca83ef0fb62ea494b8fc51fe60d047c542458492030495e415b848a13bc25984c30c3a185c3ba80f10c3e17ac0ad80971a12141c12d8c470e1a4b043ed88b187da607a0adc6ed02b6187430b877501e2259c45842458dda259c30e86170eea1a442f5861f01e2056c26184b309de28bc12288b18a0a0bb41f84245812e05dc3ba925f034606841228cb30fb64b043868d6314d222c4626981326ad32ce1f69820945f13bc30f8617145e025c659848c945f1bb427784b30986056c30e86170eea03c44b3861f0bd61a4428282ed145d378e15c9134945f0ed41f687db0a3a1c345174b3f98c64e9459449d5ae361d9c3b090f482b71bb44b382ff0c3a185c3ba85e70c3e378c2828413082236d435484ef2aee12cc26180f1098e17bc2f58b3f09020224048815b1c4e27543868523245a55924eacad130264ffc4ea91db2ec241bcc088335205d27566428a5f13a9389e25984c301e217bc0e28e26967f1bb44b382ff0c3a185c3ba85e70c3e378c28284131b6a13bc2f5848d05323b44971933d03021f5c59f93c30a45378e04b924f30520a626e3c365051d30fe956870c92cf130c4b34b3fa7665e843eb496785f20204078815d022a259c08c810b0c3a185c2f585e90eea0bbc59f83e72d220abc1a3984f30392cfe2598617022e0a64177861d0eea020430f85e70fb62cfc246982727fe5c2c4c74b3f8c3a185c3ba811701e2187c30b86a907e20f548b840f18c3a185c078808109fa27ee3ba95b692cf187430b84012c2636745468dc6824f21744c440f18c3a185c3768127098e130c25980f105da4dc42f482af0eea17bc4b384ef261a56dcacc84dc92cf0a449b8825707fa17bc2f585ed09fe022404880971cd24d5448c982512ce38b450480f492cf17bca1a89d481e31bb40938df1098e130c9b884b304ae0ff430e86170c3e17a42f3829905da259c07884ff091a) (ReplayFast.packedGroup 6 0x24ba198c0430661049e3fd81269c9b0f84726474f8e9e3c6a4d2c42913494ce634192e6818f0bf406340d3808a034c4f7c1f107e627ba1d6c3b5075928a612997f8872b100c514439387260e52050c54d0141177e30185dea5d31864b564cd98c323362954d6f33005450e1ff9142a47b18849ca521d87fa4aa2256c7b509591b6699c86d8a3a31ffc8e845198bfa14627f4c5c11fd144e6090983e9c2f0fcc70b46a3902e1a8a1d4c7f5075143b61f99496973304845cc50e98c325e6a806d6af250120d630e9636888f20d42235005a4465a727f6c9e305613dbe0908253307d36765cb8af10b662e2a6cbc049247920ae334882a97b32f646cb83570a663fb26cbc5310a963dba686d0e91a1a403429990ec9a1b14c42a5900495831aa44cb893f2601031e08b80c692cf4c2cbd340c785de259c34182b11b3a031c00d928326ba09b407c8d970f8613f427989970532343494e980e818f0bbc97486830562008400d935d018e09b4c19831f243a17cc14c930109fa5172063c26d25d21aa49aa82330456031c261820b22724ba43549355098612fc0c0808105de1a0c15898331582327c386834717154d56341826d05de0ac49ae98330036008495e944ca5d3259c07c52bda43a17fc145831e9a1b1e2c3e18d0d0531467e3418d9d26b146166ce8d350e0e0b8cc1951399b361874341826d227222ac6ce87b50f7a24fc2ff870705de60ca89cc2ef1b36187407c913927a65f0289cc26d102a1a0c3da92230f06045c14c5097902a4f8c6ef50758a76506a839c3391d412eae4058baaa0bf3e3484b82bd2cb1414e33e86c6a08f378c85e463f8aca158c31f845ca04730744088be2a02b00a4069921091e723cca434f77857644e25e8cd65099e2f4277fc61d0d55321694897330d1d0d5e1ab9075201a32149744a9b8c562a6a642cc8526aa417c2398471233d32168068f7726aa417c1ab90750c1a10bc75088e511ba2124447901520e632148c28efe990b0d5c83a900d058a414c15d902300da321280acf77052e0a4c77f901528e6411a642d18d19093dde9aa905f007a4032642cdb9257a411a497c4df29b90d5e9ab8eff125e41cc1ab8efe925f131c7bb900d26aa417c23a892f208e3a8415c8349064e408c6428106a6af4d5482f900d007a0a5c8398291202a18ac54d9046990b0b7c6425355a01a12fc83a84c125d14c663b3819312f94ba61638f76a57b0c9c1ce8106a51b15d4b5e519f9dfe0a5c83951858522411ca3b90149d5b14841aa81068ba712c43c04357897e417c239904703260a4c80a900d0ba6130c745407fa48e0d5c99b807e9c934c44bb696832b9d38961df81b29bc338f4bd7866e921346648cb919122be24248ca4ddda852309a335c1ff04f5164e9bd92c90c5d0fce1f9812304ea164c14b97dc8b270bf4335918507fe10042c98f1d1c492f9672984c50f9919ae5f28401161a045414b8db52f3219ac6ee4be597ca13ec1f94ddda86e10041fe919f151a53e25f2c0bb309a221c5f2966908022c348cf984d081650dc6f0853b0a5237747569269288137861ff840107fa2ebc5e68e9116d252c26eece49056e37725f2d84d08022c346f080bb286e5d248cf840107fa51245f294f8a33f50dc11b83fd03fa41aa6f0c40b0176221ca1b84711bc2044492b82bb1d953ab60228231286a3ab23d1c7a3233e46643d0919ca40b0a2cbb94b6d8a922d1e01d8b468db7187436d9808958b020417e8ac496cb2fcc29042aba5462db41e383d316c9081615582051c0f0a5c0d042ab84a608140cf81a127261dd4948823b05562714bad83e307fe5ccc703881b131a4d24a448745073a05c40bb94cd0a0e51b48c49205181a3e145c5833f064e40a42389030a40b40b45be856b171d46268d087d9181940b6689833f064e40a4294902c9c0f08140d0808d040a094c0cf93930eea4a4411d82ab138a5d6c4ee80811cea0bfa4e2c08101ca3f72155c1bb231108160ab815503760ffc129808101ca196c00d8e072b2208149828749052a5e343bb420587fe06ec7038839040a094c0aa81570cb602a491293710102039400d959105564dfc4e287931c9e528c383870b2f1a1dca703c2ab04a60ffc0dd815502ae196c0409227240a0f7c4e2866b0cda381c91b84fe938b1dd4948928d1c9d0aae12983ff037605540ab865b040a02b405882a505564fd49b88a35138a0f8c70397330eea55cc71189889c0f020433582fe8cb7020407287fd1fc108160aa81bb01020394100914d1c0e196c90292bd03fe08040ab815503760ffc129808101ca200415282051fc14af604082fea45b020487580b11ea548160dd8b150755381e0ab815503760ffc129808101ca4c149138a351426200498b8e07052a4a449f8465b9036196c1d791db961a2e1a32dc65b2521463e17f918d85be0a628c4d605076546163ff93191b69460637997312f3613948bdc2e32cb545c611982371c3d157e2af850a82b304a40ac512ba256441a8b6cf39066a3c927ccd16d058e0b147cc516da2260b0c7ce51278df60cd43ae85410a054416b9995509817302c1a350af868e2e5281acbbb25492eae3598697175503ae2ff8a7d01d53ee63e48da09e5b52b46a04e09903a5dea6d5cd811a512a569028560950708b411d819e9323008400a82a51435238e41783432a22))) (q (ReplayFast.packedGroup 6 0xffa205c63100ae00f4132860d08323afca6a8c831d42236c34982bb11ce224449388970892518ca30937306f20c140b7886928d10ffe03e8ef907fe102c800803d20260d24828860d206e10bc1a490510c1a23744479344881701f477c847107ff0a5c827407da00200c41a490510c1a102c8278475058e0aec80d8a0111b6239446e88e71122229c424888f07fe412c03e901329aa4234717849101b649dc1269341020101f61a4905105be3b441a9903703261d9c32c838d00f601f436680d9265d102e239834920a2183481b819305265f9c80943fd813654fa1f9c54706ad0d2604d83fd209e400430484c71ed600d41a4846307e64124376842f1d4240dc46d82b9068e0c9c448901b0c3a538c81380f90e0e1ef471c816d0e450fce1f9878d1df10d261f98ef92cae1bb481b809b209240042638f6b006a0ff482786090242102c2178ea111b60ae41a4889120361874a71868301f240342ff816d0f7a1c8e3129013139a320c825837928c1102e82483fd08e2413a1f9c4bf07fa413c824847500da0fca201c8351dfd0ffe6858de50aea37121fec4bf052e0a4c8248ef9202611cc80086151df20144b1a8193206d0fce80083fd07e6404a1fecef920023afc47288832cca04842638f6b0572406c72182df0d06006c010935d206e0d1c193861d257a409a1f9cef914022394bec88dd111e212446d923f112211d43488fd31c5e5e94a928491101e0b441f9925b07fa3dac25d93db209a58ec80d43fd857222621f9d28d11b50b5627982d487d70fac1f990d1058e47821f9c2c3059243da1f5cf911ff20b147eb433b81363fb2192c339064a0cec7fe419b810a066a185cf9324b108f63719642846f02140468bba80d7122c0354123863e491c00e91712535026e04d84bd024508be0e0887f12860cfc3af854b0f421c8a091c23d07e6026c09182750ff20ffc3f8822f046e0ff414c8043289e5a2c3e6830b07d6100c1f4820a88070fcc04d823d024609d414c84390bd61ffc3f88777289e0ffc1fe88b087d70c2c20183ff07e6026c11e812304ea0a6421c85e9055e513c3f887f900865a2c3e6822f046e0ff410383ed1a810c2e260809a853f2c441858a84847b026c68c840b28aa12bc27984bf046e221c4029153053e0fac04080f707e608f43ff856527ca5c4c6828d2b058e35dc2a88ec11a8e3a8c573852d19190a7e4029459110e3464a2a80810136186c1f9823707fa0a7a1f5c8871a325154040809b0c360fcc11b83fd07d6339ca2c8805053f19dc25784bf002e324452d9737053d0fae68c83eb100a32ba1f5cd19110e33b42058c6f28aa03dc091802d153614cc6659483031221143cd814f067e32d214fcd19045e08dc40282070c8e1fe41ff87f107fa1f341f595dd068e0a7c3798b2c9537047408f8cc528b2339a443c4bd013520161f997270135102ea1e809a870f0e1c5518acc87e713ec27e8db4853f048c70683551bdd0846042808d004d026e108829f0816026c1f98cf288170a7c1088c7919462d5c14f82111b060b1c765429f853e2d6414f8d5d08160b1c714440b853e31e45b0429f853e2014205429f81360fcc14f4805806e2a6c091429f853e221c402834119fd2016091862b0816201414f8887013600f449283f310f233fc662889106aa4742641c607273531e6108806d1d192d865ab8c8696b3026c1f98cca96af045c92b4b33951a02049ea44018b124b0214fd3e3053d0846108840b024610041fe8d5d052e31e4599979905e611cc41f8ac711ce224423f8d6b28c208e41aa94c49667084414b8c791aba102c20083fd0cda2ccc2398aa0842308449fa812307fe10041fe8b59053e33fc6688805198a0cd45ab8cca829304740a44b59a7ea084416382c31a8a3942599c08128a92cb6200840307fa2cb45ac86bb16c10846205829728aa03dc1088c791666320c6e08d909907048c028861108e653a2599c12300a2362c23995cc8423515407b829727ea102c0918c8304220b1ca0d8ca88423534c20581230fe208bc201829f19fe332c4028cf918de33141a083a52c320aec1aa8eb510f2118c65f8ce11666336c91f8673001e5d141084c83852e4fd4a2a80f7081608f41178403233e130c641829f19fe332c6768547286f0d046aa4c8382460ae4641941b88e65492573c1231952351c714805103120cfc57353f581764f8e1f9809aa72b24fc3bb535985d65db4b2e5357a6ae0b1415b9020a6af402c15f8ffa97eb2fd4b0a4f75afe24b620eac1d520a23dd40eb906ca483074c7ad479d80a211dc3ae96b924821e727e9c4752e3907567e981d503a23fc27e9cfd503a64762785cf0b03aa074c7e94f0baa96475a125c24b173d106e23780531e1508fe20d823ea11b014423a94e897eb42341628bf4a11b423415f90c2a43b56c490e52ab9c261a5c40592aaa6ab3b6cc228f14a64f5a1460d4127aa9e26bca4f95b1024e142a16ec6b305b94746599800d0501195e314846b0cad46162ff89e5137e1f4a8bdd18d056145c6b9c87d7063d40d63fd91d08a3317dc28c4a0387e6280a806c7c7230903ae09090348047008c0754f1b846a45c2343c68722f509061f9824085e700c41794d0981e634221d4c7e907511fbe04087ee9a4b3494806410d87e6043241ec3f310791a2e34593268aab0fcc2aa492f8902) (q (ReplayFast.packedGroup 6 0x243c91f8e03095e39fa846c3f30a7a12f4744490d8eba182c231946f0c522432837c3f30a82419e2e8905b89de309a795c54107e531f62a08c7c9dab1e647954ec791d623dc25996c91cc13aa66e78e97adc2398273dcda5052a323a6ebc26d1b9e0ae46b345b59bae12fc26383f301e2130c2da86110a82395c677891119ea1b946608b05973632da488c5cf0eba11c42bf8911160916d607885cd19ae39b429e96c911fa23e444189210b6a1e646b380351cf639c44c18e109cf71b9407c82b91b9d32f665e84449baf12fc25984c707e6338c7308dd709863a6a6ebce7b1ae6151c3cc803701e231f474f86e501f20ae46eb4c7d8b9e31f2680c5cd2d8d330646d88e1247e2484b708d0119821e6407c4e7b8b9a23142a396549caf5b2442d94ca91f723eca374c7d88e231f4bca4d9399ea0a5c6384d018b9a16d2656c46728dd0fce6c983f31daa3a5c65684bf1cf612cc75484c71a0211cc72b4e9787e63b543c68e7b1b263a5c75484c3098e3b1c68096c9247e236c29d8e869d2f0fcc2598ed49caf1854b7243f387e6364a718c0371bd3183421743f39cae0fcc43c923f2d9a37a2234c5d10b9e014c234844487e7045430783f3008a38c41ab4e57858e34026f4c4b51d510fce2e885cd05760b1425a8de91cae3aa431684c103fa3a5c33981cb1cf63b1c24a83f32dd915a61069229258215a25e3c2af243a26bc2f885f702ea2f1a82bc767286541566b2902aa0a306ec1ef8208a09f5f14ad684daa09b0944b3c504b852e37b2824c2c5056e550a816d05508d6416a3ecd02d0fb107a604080e502ae065c44340ed84a60204072823b00b203b40f4502b810203940468085110d3d3604080e509ce017c4434f4993b2090a5d0cf4908e22e827a4cf4908da11ac7a64f499e92478a813c0a308b5406e3a18772a0275c54b545001812e5ed27fdc41119b53e66260848c96bb028c9fd4aa595a25c2458d4a9385de2d221bdc37b154a0dd4549437b87020dec5ae4f799f323de2125c8112df6092a7f6c7c702421b6a322d37b0c8a3b0234ccfb11f8e3f0c7df86991f2d3f4e17382fe9df33be413d46b58d6a419c1ab4f8d864e0d04083437f86fe29527b5cf6305820b1c7fd4273924a09ca7b2c4771f193bfe85b90b90b1642ea77ec6c305fd09de869827706ae0ccc0834277866a09da77cd7d70f993b6677e92411ddd3b2ebbc834b20322e3615c8f688d871b0cc1d4b8385224c6c04c4a4b94962e345b8942917053b260a083fe8137026c9ca4ac181362b02760c09b2309049e04d81269d77026c8c0455f8136157a528c09b14a1196e04d865a9d6f026c88245938136164a36dc09b0db53ad604d95448abb026c2ae49e38136278a751c09b26d93a3604d906e8387026c0e14a9581362a52742c09b2461394604d94f09c6b026c7b24c0f8136303a36fc09b0dbd2ace04d8ab29c53026cae24e1f8136545a70dc09b284d383604d8eb69bdf026cbde43a781360e9a6e0c09b2f15358604d8d609b6b026c71a4b1d81362c722ccc09b0b3107d604d81f49b3f026cc024c55813631526c8c09b2fa11a8e04d86a283f3026c0fc43a981360ea26c5c09b24791e5e04d87969b07026c9744d7781365a426b5c09b2125357604d90e89ab7026cb984d538136415a0fdc09b03f5352e04d93289a8f026ca714d45813655aa69ac09b2c351a2604d86889a57026c8d64d19813657da688c09b2659342e04d8e1a9a0b026c7644d038136387a67fc09b1ab533e604d951c99e7026ca524ced81363b62675c09b2475339e04d937499c3026c7424cdb81364542668c09b1a69332e04d8d52998b026c6a54cbf8136367a65ac09b1a21284e04d8a12995f026c67549db8136276a4f6c09b13d9273e04d89ce82db026c0b640a38136028a4e6c09b13991bae04d86ea9397026c4e549c9813627224e3c09b138d26fe04d89be8b3b026c2ce49bd813626f24d9c09b136526be04d89ae9347026c4d1430981360c224cfc09b133d266e04d899a932f026c4cb498d813626324c5c09b1315262604d898892a7026c4a948b9813622e241cc09b107124fe04d893e8dc3026c37048e9813623a242fc09b10bd201e04d88068ffb026c3fe47f781361fda317c09b0c5d175e04d85d680e3026c038450b8136142a121c09b048532a617095c69947588456bcad70af215cc61c4ad7a8122b5a648c09b1d753236646918d16f239e2089c09b051e262408994fc991b026c13687332e621db46c0898d05c639e2643d7ff280a5e7c61e4c79807e4f1a1f9c54907e531be233892a95ef36e457b4c4da0320ccc88f4b61864e0cfc818902908ce40aa5acc327067e40c25abc34106ad2cb604d956b00425112573c24d26a12b36c18925494b7005445e499394b645344c94a5b8e92296cb9f8db715470fc454dc20507d1296e1499304932725649828081305d22c6238973a915f026c12989930fe103d604d94af01ea294244cc2e32f81225e04d89e32949221e04d82531a0521a604d81a1011a5292210c1750841211600b8313266920163e6878918991ffe3e483f08ff315042a183568fe3094c45747238136185c3b6876b0cbe26fc91193288d9b14a47484659881a484ca7a4449889211b42328f3a8893471c2398f3c87ff400403e90490692414426082c71ed501f603e8ef90522) (ReplayFast.packedGroup 6 0xb1c76146ff826a12fc25e86ff0e4a074c476d0931d851c962e88b1109de2c5a37fc4bf0dbf35241638d0687e70e9409a83f30b2e359c16382c3057239dc71b87251b9d165e23c984c87e70e942e885cd07e63974c2684af097a13bc6178c2d0fb64ecca828bd3176637dc1818b8487e70fcc2cb86e50dbe3b1c73b46e58896244473d46df87e642322cbc3f30b2e16d68468e768b2f0fcc7388ec728dd0fce1d284bf309a12bc2428487056a23ac47b96c91d3e3264752860300564c6470c42b5a8de24446524135874a0fcc658813519ae12fcc268cfb095e118c23c848519c6337467a88f12d9904d62cb8cdd0b6a33bc36f86ff19d21b9409a83f319620e942e685cf181a11fc2408cf518e225ac46d88e1120e244c15a857f198e1d5c1378b0d02ba2824a5787d72a5116d665b86e5007a16d237fc3a507e632c437281350b9a173ca1a815d005201040e58cb718e21854239843111b6238491f891312421bfc2bf8cef0eae16e43cc87328dcb04d41f98cb1074a14ec2948cef19d250bc2e1815c8b2f0fcc65883a511da23ac47b86e50a7614a4677859719d11b9647688e711b6119437248ed88ca112c234946f197623b463841358ba2173c0c2813519de14ec47d8cdd08ca32f451085d92e1e243a47dc13519de14ec0c285cf0dbe288448988e10dcb502c65b46df8a7611c42398cf518e241bc3724135826a11c42398d92826b17342e7813519ea181c36f890f122648fc48388e10dfe33a42948431000a144237fc3f319620e942cbc7050b2e338cb6684c319f51b7e1d283f3196206142e785810b0e14a43ab8ce9285e17043994135826a33740c283f319620e942e7861908fe18dc37f89170b02161c294875719d21b7c33746ff826a33740c2888311f631c40188883109211fc1f98cb1074a01ec02596610dfd23ee09a8cdd07e632c41d2980d0dff33346928cb719a60ce41504135830a119437f8c71026a243c473844b28de32ec476c29519e904d61f98cb1030a1bfc6388ccd03320104232843b074a020407285cf0b02161c29487570ece33a467a93810e0a04b409a8619276222e42cb94b50cb602c499846ff88ca00c449c84688a2f1bfc09285168c1711c4303843087e723ec67785cf0a7e23b466b803b07e633d430384710862182c4708cdd122616040c58c71090230321f9c8fb19de14fc48f848b08fe0fca48fc29711da335c47d8cef0a7e31c42398c0c8dcb0e9430c839719c632dc6368b9b19f61b9466048ed91f633bc29f83a50b9e519c3108c7111da062c66e8479095e19dc67184bf0026303467d84772d9a33d447c863727f6244c27894c10b0523ee47d84bd19ad23ee2a184bd19ae00ec2da460b91f624da2dac4c3096233ec6368ce287e731c44768cdc874b2c141d2860b0b6a247c67d83f3097a12bc67796db19c52c1648f83a50c160fcc25e853d19dd247e26083a491db173c0c5846d11da24462e885cf20fd0e961f98b05074a244429e8e6c92233cac1d2c911160a0fcc6038611006245447158433123e239444183a49c572c14603891100623aa42da91051d85247e1f985b5123e38aa8a8c5b507e635fc48f8d8c980f0fcc2da8e77160a39b4b6d8e610c1612d466b4911960a182c2da83f31222335c73b8e6d180e5b6c25a8e60980f24445828c071cd924461f985411221434e02d805913dd24468698b050b6a24447618d7f007a4416636891d896a3a6a488c5b507e624446c694371c5524461f986112d9e247c488891d124200f491f88e12d9a10ac2328d8518f635cc1cb8d6ca1a70fcc582860b19de151c754906f807a32da48fc611123d3aa61f986110c1616d467d8cef123f247cb674e57815e02b47544e03806200ec63a4cbd8ba2173c2328581121e244c47388e1197931b663696cc960b182c2da84c5096233ec66b8ce32d9a48fc46d8f2b160923c6b7388f48c1741bc70183f311e2434c258860b1cae4542869c0370c1610cc86988e09c0723c47019105095e45461638d72a20b380c730906f2dee127cb7750e9944a37d2701d06f07e623c42e88e0311f22484b6790e91cda17442e68c27187a13c42e08c450d2e3122874c4bd0ba2380c47c90d392425b3c849506f91e2301c8379093858e35fa837c8f107e6150425e908c9d27327414b8eb29a0317342e78c570b823142225c5d10b9e112a63ec697018229d2603c53d07e5243604f85d10b9a5b0c68048f18b6a243473b88f10b6a0fcc29e8c7c91e316d44868e77095e3a94478861b1d9a36347498c0710f13a4e01a85b507e6260c71548f1813e16d44868e7711e217442e6849711f22484b7a8d491a0231f625e8ec2980f48fcb64490d91e216d41f98611006e150463e8e571d9a3a94603890d1d25301e2da83f30a82173c232979511c2244c2bf87611c5524362e8839709be32ac2398c0691e341bc23185b507e623c473b8479090a3a4c766946f0c0a1d7447389330cad23c683784630ba2173c486906711e212142438e8f194a014c22288eb11ee380c2578e9e91e3419c23185d10b9e3974738848b191e00ac029844511e2212464795ab1c2142361638d66a0cf11e423f8e70921b41bc23183f30ba2173c3ae890d08f2120464790670a7a39b42588e611c0623e4489858703263842486c3f320de1d7423185d10b9e243472e908d0afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c40e885cd0792170c2e38c5918ba30f42a181810d2e35221e4c1dd09e60394277818103a210a41d285cd288e134427184df093e0f242508c190ace146cbf88c5b0c3215f45d0902b15b507762e8818103ba12c40e88c27084e113629d8d3e884f1744613834f8a8607420eec5cd0ba230bc0de81d108520e94ab685c30ac2168a0c0c44d030204ec0e88429074a1c4c3f0821d042e1f741a78705256a129c21384f301ca15e42ce84d10b5611541da92f725025f2c2728599103a166c3d6897312ea21ac46b81dd0e722c1a2cdc21d0fba2cac53c927d180111560c081d10852167426885ab074a11341a78705256a109c27980e50af213c4253859b0f02167cb82845516562bfc5938bab15d1167e9d98b0c8b3711341a7818103a210a41d28705256a109c27980e50af2129c2cd9705161a05744c987328b3711341a7818103a210a42ce84d10b36109c27383a50e0a4ad42ad824309ca16642d584f301ca15e427884a708aa2cac593859f082a57722cfc7e50fc24aaa2cec3a5069e129cba045798e0a170c0de84d10c3a075c91486fe884f129c1d2834f0302074421485d1186a109c2b0d74109a1109e2e88c27089a1f8410e82170fba170c58b84271709129e1d2834f0e0a4ad4226818103a210a43c489690b8208cc268861d03ae1ef435081212fe217fc6e096b4894b332c0ab9316869f04ec0c0844d069e12942d085a30fe608cc2b244a5889a060499b87e50fc217442d585c10b86115458b8b2b15fe13c459383c72555115622685c10b5604ec09a83a50e261f842e8821d042e1f7422a81dd10d625cc3d68c3509e6030453c4455889a17041e283dd17c10d3e99b83a50e261f8410e82170fba173c61c8bdb08aa34042e1834e88ab4cdc2e78bdb074a1c4c3f0821d042e1f7472a980118ae0d3e1a78b22889b173422a8c19187a11342bc8ada88ab17342e884ef185d11362e68c3d0b9a173c62883a5285e5b2c62d85d1185e5d7c226857718310f3e33c8516830312c41d285d10b9a0f2422a8c27185e0f3c0c084a5159615843a394af02ba11749b081bd1c46058c40a812d0b3912960c08455010213fc1e785cd0ba230bc61383c9074a1f8410e82170fba2e142528c350e66388c2138c772b862c5c2cf8cca894b555440b8789139a24bcbee4181879e11542e885cd185e129c4ff83c9026a114c27e8a670302343c0608b168303174422a84b103022ecc61381d115962e141bb853b1c410f3e22a85d10b9a30bc25884a5094e27fc61383c903a210a41d285f9079e1c14096859f0d462b2c2b087470cba5614020848c8d474ec4bf88619091a06643fe45f988aa174461383c9181217442bc8acb2f9615dc61945618ba2230a0c0c3c90302218a22ac3a508aa127ca17445589be12c41e483cf8b9a1584b8b85632ebe1fcc11985a5187a316c2bd8ada879317342e78c2d093e31421a7c3c92ae9060625883a5161a54142fc85cd0b9e06041a794190d46115460a434f874a1744a17849f181106062fc813503a200dc1d28b0d2a0a19643748707256a50bc4768b65096610a400986ef2c5210bc470891303024b2c180826f02761c4c3f085d1043a085c3ee96ef170a13ec27e84a51862299c4888db724462fac61a83cf084e59f439288d102ae22b45658381069d24462e88b8503a20e9410e82170b9e1ccc6198e4d0af62fac56583832f8a055c46a872510d628841e6927a91db0e9458687072a0a1ba496e92b48dd317342e786e88cb35414383840d0cb253d41f182050e6517e61d284b12a0a2c342e685cf0bf21ba6a0c86a309be34f462846a38ba217342e787d7185517e61d2942f093e0e94586846308b22d922dac5792ddd115626f8d3c83af1c1473141d1826a07440eb84af097e0e94231984d0dbe12f422a85b5058e35fc4868d728b6b3b0c4868ea488ab14fc47643f398fe17e43918c6a83af07442318135074a115473683f31ce2186437982931b4a16d473096c911f223d4490883b0896397431b866f1ace1db43b582c71cee075c4df88aa8b771bcc1d2861908c619bc3b6876b052e1a24647846d0bfe360c72e870509d658022dac4b30b69075e1d285cd0f321f1c2dd81d71c6d0fce0e88477191e11ac72e980d0c8e118c1d2891707e61a8c3748910922f16d409a43f383a211dc647846b1cba603402f864708c604d41d2861d0966375c3a78911122e4f2c6df945b0dee0fca48bc3a500be60346eb874f0c3a2074b3580f929ba139c27982ff05224d62488cd6111e35d1c3bb474f8c3a1ef435087b51d19115622a84c31ced1156846813487e75ba46fa41d18e9e13bc09a83f308aa1d3c0e88d270ba2173410b82250fba30bc0de88f114ce170c106957f040e0ed4565825717d659f446a88550316040a478c3f308aa1d3c2e88d2701020254565818b191d074669385d109de2c5c1d281d103a617447368e370f9230d426184fb09fa31f473b474f8b9e305c3a7845507e6349c5888c0d028e2df23a7d6d908aa0fcca238135074a17442e68c19181227dcb8381bd0dfe18742da46ff8e9e12aa22ac3f3074a17442e685cf0c421bfc47885ab095e244460c8c09182e27dcb8381bd09561b0410384552bbd24462d59447074a11e448884ef1859244631085630a36560a478c4bd11e123ee54a97171ae123c609a8d7f097e) (q (ReplayFast.packedGroup 6 0x62c01680e90ba217342e78879110248fc4238915092201ec2c085871b4a002c29f87572aaa39b473094b5093a19cc73b40e9818a00341d284630902419c64796c51cce03a430e8e771ace060410bc879247e08720c0c2bb2cca373c1a2833321d238da074c0c508c61204647821d074a0034b628e670e0a062c2e788f9122639ac2c340c5826a03a41d2400d83a204d41d2800d018a349c69680e98c4211e473940c5801a04d410b81f1018a008490a8134818b04d40f880e9074a089409a81f1045203a402283a50102066407280c50462009c0968241309a12e40c0423181d20e942cb80e900d20e9412097dd0e0a4ad4229845709fd085e00680e9026a085c04080e504620a540f280a31a1d0a5600682170102039409a80450462276470b4241826a0114733821d11f220b428b840d1be908c609a83a5015202bc0558a3511722c349c082310996395c73383cf1be908c62e685cf0b46314210bc0e9074a085c112c597026a0114a1a8c231cce37d41e7821c842f03a409a80450ba207fca1a8a51042e399c73684e70a4e309a10bc597074906062d196de81d3074409a806389823972006c00d030204d4096806301d207c490a40c5898a04d2031c135074a1c1495a80c501ca04b402281d101524c5c01396ef00c614ec2628e8881d304d41d28705256a031407482330156034a074c135074a1c1495a804503a2090c2ae88b902fe156c954883d1ada07f46e982b71c7503160968045010256ecb1281e503e20314074817f0485060609a8115042e04d427781812ddd085e10b8c7508e604d40c08c0c842f085c14b8d42842f04d410b8181898a060210bc471026a074469681dd030a0964683400d83a204d42e685cf001a34e469685290692085c0ee8185044a350c23882410b020014740890e844b074469684810c6e0e5c2418d071a665b2c01e8c6d28fe352210bc00d1a72380c63a84730482064c68d41dd8902017ca43400f8c32003a006c135022a0032007c63712ad003600681dd030a04d429483c8801b03941d2800d0c32077414a8473030a089409a804503a217342e7940b11b6238491f8907122624842bf8757001e3a0c31b847f08861bbcbf28c18801f17442e685cf0a22143c007811b0bc61bdc24e8135074a1734118959325f2072c3cc85b9123900360ee829508e60614112800d026a17342e78eb30a52502c46d8907042d0a56112800d03a20d2422282951d1e3acc2408529069d0a56222800d044a0d240ee818509160a5415a4445801a08941a481dd030a07446528c95193a11fc29482b5807a074409a82b5194a325422186ef0889110e00d8442856b07449e0805f069e3a0a0eec225001a07742318473056a3a4c09a8115069e00f409a84b5088b131c64c8c6d1955110e033806301a50d3e0728135008a15540e881350ba217342e784b51736236c91f89070a22003c08d8497004e017c73f42b588e6003414ac5291d250776112803d026a09040ee82598b9e5394a0542418b9e14a41208580844b00340e885cf1b0a35b46bc847f0c6e14a414b8c7b006211cc12085810afe06143ab822528fe20b46c688e112c109062e685cf121e244c48388e10a1e1774218400d83a211c400682411ada35e424085291819090601e824108e2181c2e78185085e238448985810b0e14a43b38e1c8483003409a8045048211c40e881350b9e044404c84811d0614a4a0588e1122615fc3b38e14801b11c409a85cd0b9e003464e852918f6502c46d88e1120e244c288858102360614767400d88e2181c2e78031052a10c446d88e1120e244c2c08185001a089609a85cd0b9e35e410bc51102363b3a006c607006210c446e888f11c2248446d8907026a02ec3f285cd042e08943ee85cf04b21444287800d02361784a5f97212b26510432a81cb24ce16dc1628e4a84b304d426b8e45058a096214ac1350a52077629d84c51d5d07460e881dd08760a545d0834f05690a560e8844b0886111414a444b852a32b4222c465069d0f2629d82311d5d0d3e14a8135069e131425a83c88887112c1488dba852b07440ee8e7108d651bc47588f7043907460ee8295043a23d441d81d0852b04d425a84c5069e0a5423283c991ce236c1e488eb11ee17442e696d70bb612521e4cea51d36183429d842a852b04d425a85d10b9a173c234844b08ca1114221800b0002176421788db247e125c64c82951b590d3e26381348693045409a4259826a131c75c421d826a131c25a8e772d9a39820eec4c1026907462258da503a251bc3728e7083a311b42358c8f052a39c20c0c543089904d62e6818103ba2c9409a85d1185e13cc0608a728303077409a81812dde13cc34f418183a2130c0c08135069e1b7a0e8c1d105fa077409a85d109e22c5c0608a6683a307740e88429074a0f2498584ef093e13cc26880e50c3a351c12c93ab0b4208d462087050d8213b4213821d0ab252b46a5881d2bba0fb41a4421d8fc208742e78bdb2dba29c46298d09273e2d32213c61d0f7a1a844e685fe8793077409a85d1162e0304533808109fa2b2c2da8c08869306040e88429026a38fc1a48d21121a392a0eec181074a077427883c90986083421393ef18fd109e1d283c90302130c10687c7076a1a440ee84f10e261f943f085cd0fba316462e87ab12e2252c70943c983ba) (ReplayFast.packedGroup 6 0x15661f086210e0e09bc2ac8c730e0e0c7c1ce862104de0f3c25793088ab31c1c18f86210f921f043dc826f0d7225fc66190d88a231c1c1b98511273a0c7c3e087b907c2156417f8751305e53f43e4826f0ac24f3490b9549004626442f2872d0ff653bc4d545618a220f842ac82ff0e0e0dcc9ce831f305e0e742b0855d05311586bb684fe8abb19b49c545598ab21b8c1e7455986e64e741378707063e15643a984fb05ed15660628749139514463838373273a0c821b9c37307c61c1c1908021063a005c9229505044609bc47789aa89230b84156437384460dcc9228707063a26ac3838373064206dca8282530e790dce0dd878b26fe0dcc30c85e904461c1c13785110ab215741488561054a15a418f9247002e4ffc24892d88ad34c7c45495b68ac34dfc73c82b10b8a00847f9831e8abb37c48c6829905fe382c40b83650dc6142a2acc12b02be2824020917a8a23094c9738a352c090dce11193d280d709543e387c5098e0834914806b0f8e048430e87b50f7a1f1438292b51b825ad4760406b84aa1f1c3e284c700d6088c914856505ed01ae3e387b50f7a095428586eb0c3a13f41b984a70e0a1c1c035437396320bfa035d2350f6a1ef412a850b0f8e1874375889927ae1f14263820d244a48a403582230f32072c17386c506e62824a1f82ed151a12fc48491b716d101ae26387b50f7a095428586eb092a1b1417387c70f8a04849129229041a090404094ed010e01ac14c44958102056a12ac7010c3a1cd4111c72d04461ed43e3812104aa1a7489f86ea84ab088c3e381210f6a205412a82a99206142a12ac2230f8e1ed43e2872b0e5a2054253815b0ff604846e08f930cfa020412a80cf24de507ca1681bd09fa0124020856909290a3617e80e50d71088e146872d0e560aa425383e308d21fec11187b907ca5fbc14986e10cda056c66c8081093b5dd42aa42a984460a343e487b90e5a0f3c40a83a512fe0f8c154849d0953519c268449d853257d489f849d0d1d0aa6111828d0f921ee439683cf102a0e9415484dd07c625fc1f28558855320544bf83e307ca07cc0f38511010205540ab865b01ca44fcb9a88390532336c15484a90d1d144625685110ab34a842aac591286514463a389c3136644fc11d868f05c226ba256c0130036007432d94ae8793028cb914223851a1f243dc83e307ca0ed4395872d102a02ec0fe81f703d612b416884a704460f3c1d2897f227e1d1c3a280c51aa20bbc1e4803f0fee0a4401188ef01324fbcb3984c10a21145e8d38a968a2301b427785111352292a288c7d91e3e575c1bd902f14d50f2614688150f721cb439584ad094e0e941e782d1044644fc8c683c8895b0a340f581f70f72205425683a512fe031466d815b021e0a62256c28d07ca1cac396811501ca1ae417f44a785a2088c53e446985c656c2146c815051a171c713428d88d20a34937449da31a51ea24acba12c410a3623481210e561cb440a8491092a02040ab828d0f6e142c53e86b902b50a3609085931ede021432f828d0531125624884691be22054090872d141228bc2e392c90fa6164c9128495309a13f427d983c892b12b4c1d82d48923171c9bd44698242205423481ff26f61f4c3c3872b0e5a39a4bf74469892204546f881210e5a0a4c06282ff050e11a2248c4951be2048424881150e561cb440a82990ed6272c17f8e6914fa1e1c344868e8923125408781210e5a12442e392c91aca0bac0ad8e69018912460908490892b04843968e05092317c4234c5c70b250e4e961975d20a90036006839288b700344384455801a21ba229c00d10e5089e0068226889b0034418444b801a25da222c00d1261110e006892c879f1f043dc850a879312d434743a58bae0ff21cbccfd26690d3e3c58842860f20541834349830a58d215ad7db1c590a5602d93c084b31e249d5424182ae221a118c6a10d4e18dc559422583fa19aa10ed1c121760cd48b34217983e298c5888be3101a07469b2821b136d060660f8b110b66303209ac3f12ce20bf46a0939d0982131490a8bf507fe5d5c2a48c0c81d318fc22d40c5a5221bb440d872d05fa039439586b90a1625fc3a2913f01d212d434780ad29fa4f3406240e990360bf407286b90a161d1437680e9096a4b3a074c6ed103602b42628e271331031665397dc80c706f4523402d8c3226342ff400d805a003401d8543018a11cc2e7818b0b02244c47084310c1a018c09a84c71b19031603180c518f5018e07480c500c600340168543074a173c30a8181194a32240c686f3001e1d5c67b96eb0b050606006802d0a8611cc0c5825881d30034074818b018a063464440c5818a0a5c09a8063022207740c28d8501d3003401685430076173c23894e50c15031609a84b5052e04d4031800d005a150c01d811103ba061412c84711d3e31b42638ecc80c707440628063192a00b423882971d1d03160e8800d005a150c01d85cf1c2a0634bc0858080c70744006802d0a8611cc0c582591ad900b60e8813500c603140168c8f001a0a5c6b38e111ce2085c0e0402d818a003409a83a5005a060473886190c6e359c10e8e11067e04542638ebb01ca39dc6e7960f10f203a491f85bb1d2d08761d286f3001d06060628d67018a003423b96c51cce04d40748181098e39da074c3a5018a0034b628e670e0a))) (q (ReplayFast.packedGroup 6 0x9b416f839505321444abe900d08fe13bc336846309663fa426182ed097e031c34885072ee647a40778c41004221743cc8c250e1a0a64323831b16d22ee453495e91dfe46ac5cd88db11c2239c4a1824b042a46ec8d88f390b96442a125d16522c608e487f40ef85be0e5414c80f10a2211fc136868323d203bcbb9850710ba1bb4355957d201a13bc3368647098e12cc26182e305da12fc06389911a1e092c61287c30e1a2ee4af497cf163603041eb8fba872b03c425986ed0d061aac16f84c305c60bb425f9339018e09b414b8eb70b021e2c4c883950d0e5dcc042808d19e6009c0cc94ed0f961e045cc874f06323a2c5d18b8a8d0f0e54376868301e21aac17184b3052e09b406394ed0f02017c3a789fa872b0b7c17186ed26720bb426180f109661a0c355826d052e3adc2c08991018e22a404b8091011206fc98f83950a0a1f0c12543958f164ce406387c700d64034959825f0729160634180f10d5612fc063826d18824f440108581012e19ac6a387bd00d620d4682825f19fd19ae2828c0f27fd1606620801b0d064f4407880c704da538441c94ed0f021f2c3a783471d162e2a288c2e3018e1a0c13688ab046212cc3c094ec84971e2c171850b0e760b7c26182ed0dda18cc26393d70d0612fc063826d0d2203c425990d91a0a44fc7f48d910cd613bc28882990c8e24fc01687d10e1a0ed45dc8a3d14d257a477f97cf17e2311c060858104951446341826d227e1442335c2e301e212cc376878b04da1a0c682850b227e130c25f9339018e265c8c6866b0fa24fcc94988390f9653b2335c68304da083a319c78b0dda031c341826d073a18cc17f82e30a16130c3e8861d041d18ce1ce878b0c66197626187d08c670e7420b822b0d0609b430e870702da513417693d900422f0a2fcc143028e2a422f0c143028a2bba2eac25b272516963ae8039069624f49b7887f0bc2250ca2f41638b4a058c71187908ba70124383840d0b8e4d22292c5d309fd127627982fd0d0e127408a863305de414c6a0449d85f2045427982fd0d0e0a4c292863301020bbc36395d1267e2de4091849c8a4b1fb43fd82fd07e61dccae9440f97021a5c5bf413581a2032433540c59ffe411415d901880c71ae417d86890bf2130426284f109f61bcc0e386e3081e031437680630a4a0f541f8904b0269149617e80e501923f7432e4063898217e426284f109f61bcc0e386e3081e206c4c680c5096a0bf42e294e10b364f34bae97891afa146c948806327e21494155918920962a82207c81b131a031437682fd01760a6c056855905e25d547a98af72f521a2c69d85d5040a25fc00e87470b8a14948c489a914ba2d2451b80db081e213c429926111a62ce49b993a318511ae634497dc8d470184ba546898de61dd426082fb05221b8c37682f10de61bd42fc84fb05fa0394062898d191a4a445d08959196a004c00d801d00ca0184a7e950701a64adc5508cf08cd72114013465d85fa0bc47a9902a8cab2044826463b879e1cca2fcc4fb09e2198cbee94eb29125d1cbee45e38bc611cc2388f5c8bc747c423b8f4e8bb74e5c86d45d9a89e1dd22e8ce411fc611b477645cf9dde3b6c1628ee08b9b016427645c5a9c20a549e0805901a516ee78c8b8a8b73066444b45b798222ebc5bd8bcd0606041a2dac7d72e5516c641c825f13d9168e0c6913c8b3f00bc77d4221807208822ceca3f2d6229e2298c5310a660d5a110c93d11021bc443c890706964edc11085b11049166ea70803f290e546c44587f68b2f138c7a94593867e2d5a2c3c6112c79160e234899b004212446a94581866a0d2c7d88f69073a04ac234899a8af32b246788559815a4f322aad23725421e0227bc6c11ea508f683b90fa8247160409184f7047a0a44aa48511812e4ffa11ec70702464e2c2ac8581091a13dc13787c90f821f1c661829905060d9411e83ce89ef09bc3e487c10f8e048c66185590b021c1ca8f87b929be15e4383831f00424f149c584f70b06123227bc707063e00849e2924729be0f246f784810ac50f264c084d082471604383855d0e0e1f042c08559079213dc3dc87c70e5a35441ce812307c2144404b855482470c7c00e924729be5afc137848d139a17fc0918b630d1d13de39685870b010f26a8f8095091a046427b83c90eed15662c087c709fa15622c3c7070e6a1d242ae97ee8b031f243dc85810b0e1f044bf87070e5a09bc35c8a7d0b261f5c4c98ca28b2704dc9228b650c76148a2c3c5870b021cb43dc87c70e0e0c7c00b86771aa21f0400e924729be5afc70f839d2a3e164cb108caf2aa5164e3e487b90f8e1604923870729be5afc6a885870e5a0c7c00b8677161a26a43e0801d1c3e0e7411185111afa554ca1c8a61161e2afc060818b1ec5161e2c0872d0f921ee43e38707063e005c33b8d510f82007492394df2d7e387c1ce8b0d010214444d495531819160638387350b0235441f0839d0f92491c58687c70c42161c44485108b0f26a45dc94328b074bec268458185ee1d4c1e793b30fae49143e48707026e148c3ed84eb08b115febb682d48af332bc28845598e0e15641908017063a188433b8a330e6915865438a7f070629ea2acc559002e158431084fb0ced15a614c82f1243d15861ce86210f7209bc2b083cf041e12bc34745618e0e0f84310826f18e5) (q (ReplayFast.packedGroup 6 0x515c796921b30390b6e35980db24664d0416d487382ee21c68a682f690df096c20b87e90242067c0d1823710721ff405883b0908f096c20b87e9087e04841e082ed108e21bc0cf81a3011a021411b8839075e0ec40588cfc90df096c20b87ed0fd2207c040823304760ec4aa79790908f211c12d84170fd21fac988931b10de08cc0b883af2a1a33aa437c2ed04b6105c3f48121033e068c11b946d10720ec42f8957a908f096c20b87e90fd60484947817724ba159c14882372ea24d7a421c1a102425d6c01f88ee90771c1c0918736906b06346af42f391ca2124179404d809a013c22948318f8a1c8ca56482da296453a36dc6a901ca1ef43e384ef09661b6c41686c109da08b420b482d8d521a84072872b0e0a2a5417b46db896660d2118c6db046210fc40c80e505da19b43308d150a0a1a8401646db84624abc116822b087e2064072866d0cc2141436d87fb1f261c1497793fe8db760b4340802c84634abc11680e5098608c439186da84630394bc782312ff9182e23893452732182a412c17529bd203612d85d515065812043c087011e2eea3f8c22b047648a44e347e58042264419047e18cda4f0a3eec15d00aa17862f096028fa32e1497f8b928f975e74583412790320f8409347bf87fe0154192950a8f5b3e34bb044f781ca29f427b42cf8c360b3a3c9cedf1efe3ef43b1c47322f91d668b68f0483e7079c0f982428ea350cc0fe8cf08e9f12bc246473d807a5fea392c03b00725452380c5f129351bfe57986fd82ba0ffa377ca8b0d762b72374ccdf04191b96408880d18c91b7e7b58f6320160ae4810444b8696164c22540e989ce03a2365c50b0742266a298c531240e152c83446499a8e1ef44c684268b7b372cb2045a5927e27342464533868e435c5ca4521812e2172267c2ff05261afa25dd01d200e0aec836443da73a18b450d4273938226d2110c1e90fe105360a6822109823dfa110c4bd098209cc02a814d1f8a3f0c299822128ce112a139c055029a121c148943d0f1a513c22584bb04e621fc4a184c11f8a152c3d082151f62297c2909549087909ce1a5803904e512ee3c684c11f9105362438117287a1e3402a944f089612f425d82c71ad20d2c01991c3237e24942d281d3110211ac37891af029a061419844bb897a1e3485f84af0976121ca27844b0176045c02a90bb188642dc2a587a1013e10e42f584cf1afa148c2c496bb2d8216f2267c0bb09ba2c6a25dd46709760a44a1e844b097a12bc26782c7217642f483d90b704ca4de2267c2c7217112ee02a946708961e348dc84bd095e46fc8da8151069642fa225d0c109823f2cbbc82c7016a4712062c46d047101560628f69098a0152182c8a1089509f6233971c80ab01547b480c59ffe0b1c267904480ab015426380c509160a4425d40c5898240e402a8463098e41147ff811504fa031415d86df20320b1405696b3206e0a64433918d0e021234768978d12fd09f627d8055898e015482184c1208a1b947ff4055a082130481c853b208a11c437486ef0eae1d8c3ac86ff0c92411436586c90d263ffc2609039208a1834215811511b6224420c8d1704c60b1415d8e91124e40dc80c8179204a1bf4182844b11421c0480880cb04fa015416d4701815a0d4416f8d71055a393417f46ff8a761834238842b11be224c25a903d0ce61a6c3cc8fff0576535480c90111ae20d42377c4c1208240e437786472522018c822853b0c1a11c421588dd111e04547ff97a520220b1415d9037203202b416f82ad05fe5e341d18db71ff51bbe2609041207214ecad746e98c8e0d5c3ba94b6818b3bdc21480c5058a40da372c2c5206e031414b8ef68c77020407285e70be24812267c2b9016a406225dc4812076121c81c8463208a4044821840b1ffd0316374863b20321b9481c80310c2a10bc46d863b2032031475082771d96133c820923f097640f4a3597690b12297c81f463b818a1ba431d80b520891bae1ce82768dd311cc81c463b858e1b7c7b440c58de603146cd863a818b40640628b8c8dcb0aec82240c5898e031231dd045207200c4149901108e637a416388db1ed2239c44880ad10ce5acc2eb800f0c7640ec380942521a91b7e7ff90391d420aec36f90188dc3095c82846df868e09dc0bcc39d1c0a02b49f485f709220c84a8f8d77002e05e4657889a8d730f3c97846a7806e00c401e8eda8bf317e42c997d28bf33c14a288ef28bc317842fc8a808d4b2eb41bb8abc84d722a48c64135826a1a94111826b01ca2054481877284d71a9435486a1026a088c1358ddf09e63832135c1351be209ac13797750b211a962e3813504461a7640a92cd0ee51a1e072830684ab0394353929d305e424209ac687026a4a9c34e41358d0e59142e38df10d721e2c1f193d7062a0954979813524520dc4c0b982f0d4a556235cc6870d3b492c9ff4255a6f6095455546898f6e1efc28546879be22a32335c81504462302169c1ad053a0b4a319c7932521172e04b866d200221749488cda8b031a7437345118fbe59021cace1307b2092e93a93fc81df08a450240a98082135c0878b892a3602a441c40b581de1bb434180b501e21aaa05ad3d9016a031c37682ff0d060abc40c86332e3103be3768683018e09b416f82e301e21aac1ca82990a2219b4abe900d0cd61bb434180f10d56) (ReplayFast.packedGroup 6 0x3b41cc84d30936000c7768499000a1d5c69480091dd214ac22b8ee51c822294a4584e288af134c26f84bd092d002624c80290012137c23c84bd2dea17ac2f792b52582115c72f40099db6184c77684d31dca3904004400389de000a271c6f90a5615442894003805603b401a8f170732134c24c93f7097a3c4427984af1e1a02fc29e802b006a3c5c7888f150f42000c5378f0f102a201224dd8430931125e7788ee71dd63ba4001c6f9000a000c2c585150cf2125a24cc6a7165e3c240158f8281db126408b80ed09de35f2076c399093204ac0968129003a008408b80e5093600a441c80ed09d2138cb4f94670a1e4a441e1962d09a21724a8095ff25661244347450f81ca0e82281d0df067a430a24dc399022e039424c812909de35f441c84e909360aa414b89db0ee90aa640a82a889375dac1d092908933045c1cc802909310a560cb82948933039498b815f092705840cb902a886703942c0815a885b05741118b7887e7026441c81e9025205821e1c5e70be61d14bf743a18cbe360a1ccc9a500664844a1e8399134a00cc2ec921087332694019848724210cde1ea83f1010500ce7b68f830066400a169c629190509be93088bf05a508763d6821c847f018cadb41d7971203949e6803f11de166a0b5cf37058a582c797816b03ae3bdc2608f31042b150c6aa41d7ac163cdc162926b1e5d05ae0bc8f25066649ac02a414b8a164a446ae8772814f1d2484840a18036004c445810f2a361fda04ec037016a2b2201bc0a12e5e50cc37680a7014212fca5d809d057244cc01b977918fe075c2598671236e44c48978e8710b6527201bd433029612fca5d80a1014e027415c91330c2a00dc2a388c511b648fc0b59047042a19c42fb8681225e027ca4e849b22621624a6c854f08e21d74b6a4215918a237444788e11286151c15c86ed01e2449c238875d07321aac88f97a50f761f0c13795b321f105ae259912f013e2314470894311b6241c91f85470dda05ac898949d0b16248c37c86710a1e447c455855104de1eec3e18ac108fe44b20b5c4b3225e48fc10a86710bee126c24c816b0b12134c37d94d90786447a10ac61711561e643dd87c3042a24fcac5911e82d7185c259912f247e185413184190dda126c24c89270b12134c312816b0eae19bc23f8293225a08fc87c416b8c2a140c38f83350f32447caea83c329510276a1986ed029612fca5d8419014e028484490bb04ce027425990b70cf605ac19b90b903ae5de430888c511b648fc24c946b09a616241d0842d0be61bdc2fe95d526020fca216c1d7025a422413394d90786427443186fb124e18941f988c12ed6104c3e1950687e71bb4337847f052642d411f907a8787022c5f9954900d24f221d0d0b72112231446d923f28d6162447089430a8e184401b904713aa11c41cc94d90a9e5b521ccc6f71daa575219bc0370a5e5da491f88db085a10cc2c384630c0e0cdcbbc416ba16e029c85d80a1286612fca5d90890bd61874bbc88c511b648fca35858925823bfa0a5d433097e0154a1980a7014252ec0a58615057244cc2a494cb11ca220c0b5893d2ef105ae02a82b9226615240e986ed0c3a20ec88f811d06660e620a5d4330dda05ac0a5439996da124c3038463066f0fcc823414ba976028405390bb2112052c02a94332ef2161c4a688db213a48fc25990b728d6162452f8efe82d731fc2fb8e62814f130ca1940a1a866130ca198f9f097e3ef41cc8fcb0dda3f142a380f109663f04053867b014205ac46d88e1128648fc24d8499066e5da42c484d304de04ac7e18f7f0e2252a415b8fbb01160c845f987532a920e846e0866308261f0cbbf8820866f3ec40c78fbd1f961844a1d8e99052e1e4a0b5cfbd17363dfa050c67b014e3f147e58fbd1992015441788db11ca238491f894309365da42c48fc314be3ec408e8337014205aa1cccf7f0c3a12cc7e0867b014e130c25f8fc51f7a0adc30a803d1f7614ec21988db247e126cbb485891f8650bc02a839910763ec21ccc03d0c2a14ec68f43038efe0c0c1e1839890e3596482f82b705863eaa423d6672f4e193c5d4465982424b1405681e503e233f40138dc905c201c22e9c5d30cb107d63ba90ae8107121ca27943d0eea1304a1e944f00865a2c0418347172a0fac564875f2d0d020e021944f287a020c6ec877502c2033e0958eb08107048404181f103ca033c06487f71a1e1712041c1170086020c04284bd1edd020e14a8043013201640fa943d289e010c33b85eb244a211c0418d7d02bd020e0908083283d211e4dc8dd90eea3ac2179c2f32919200e1ff8803067e0ca484f4221a29a096c1108a8301de22e417b4721ad0e169c7fa90f28b4f0b14a384221903e020427f825b082e1fb43f581210b4e21cc0d180410e4217341108871251e4afc762422181da0882390c25b10e6068c020881f010213fc09084e30946021467945a7903e020427f825b082e1fb43f4914d087e048426284c1098e12d444c88a1046608ec0b98177032e3f742d38887107a211c6d78d6b0e4230ea450c25b113202040d1810d0b9a226c9ce80268b9b017c2e6489b8192343a44cc01518f1221e0408cf310df13fc25184ec908f211c12d84170fd6207c8a6843f01020484438928f02ee49742b3819f1c2e0a5c1488085020a5d4409689e310de)))) (q (q (ReplayFast.packedGroup 6 0x4a8c1ff928901065cb4b9b958c8737008c26e42b58af62d22105cf9909fd07a6336972680e718ac0398c8283cf3d6428a41b98042322a0abc3730e6505567c6800506ba0cac1cd40ed9792115c15d82c71f5101a69dd931a804701a41768157010203942a880690046094c0768221012e1484913829904163b4425e848c81db07a403482fb1be2008c0aa815704a6079c1ef865b01da06e491381a324ba0a640bd8ed10cf2179c281874f2de903b60aa815704a6079c32d806905f603b40dcc097037103b603483df040237c40f4873300460554129922724ba0a649da817b1da203b42f9848d187e16da120c4e306e107a60348993229a079c40e82ed05f6008c0aa815704a60f0c2e5865b03d206e6073883880d30554034802303721dd41298223010208140ab973307d22004249925d10ba12b48c680e51fc20f0c178824111b212347cc84bd04150906724886e83730904129802300d20f0c10287752a0a4b7c0bd808103722de407283e9055e0a64042889b1a810906129802300d20f0c10287752a0a4b7c0bd808103722de407282990dce025c04282951a1e039c12041e983ce262414c41b98446368421982b482f726244f5828e815f2554222406980d205ec011815704a6020407281a324ba0bdc2468551095e13ec8c78fa080d305ec129925d015e1ccc0aa815704a6020407282f7089e01a497181b9262e05d449481e903fa20f47b841e98372055c0aa825302ea190c04080e500d245d44c481e925c5113e0bd8023053106e60aa81570102039403481b925c507a616f844e83734c5c12040ed88c64974076417b815e025c04080e5010a226c68781e902aa055c98b829504a6278c0bd845927660bda0bdc0d500da1ccc0bd8c112a125de20bdc37d2b0205ec6238a6b252a5a820bdc57718c65df453b40af82aa055c129808101ca02bc04b8085052a343c0f4899513c602cc98b937f2ada06e425182f702f6159c96085f329b9128e14a87eb0fe61fec67089bd0ac640d4a7682b483730214148809701022e0c96a874d1ca102be91380ae816f4f744958d4d04fd02be057825324ba0bda057c37d09f643ac011808105fe4634361875121d6094c42e84ad02aa055c32d925d0b4e06e425b8b628047020407286f30946025c33686610cd2489c14980231be227940aa815704a6217432d808128a6497487584ad0c8e039449497cf06fa02bc261806b0b4e13bc9d58f6f29720f8c18d8681043a1ca429391ba815f0df40578cf1015a2b22057c37d0c8e08040fe84a505c602dcc168e7d015e1a066228c2729b62fc2057d819236d008e2518253012e497442e815502ae196c14992270cd2198433686f30102039439980af28a6008c340892924360fa4152878e8d0357549da870f054a0ec40fe84a586fa50ca057c4a30cda1ccc129809724ba068c0aa815710ba196c14992270cd21bcc17684a5120a140c18d80af2d3624a478e82010e6624a410e94331f1a0d743b0853d1695140e3998157010203947d081fd1e3a24a2252c73304a6497442e84ad02aa055c32d80ad01f2129410089291592173c1f5833d068241f417998190a0512961299371178e44e2251c74b0de60554129808101ca128c10084ff094a35ac292822105fd128e3a581570de60554129808101ca128c7ee8243262e13fa251c88b0e96055cb4b86f302aa094c04080e50d02134427f931709463d22340c6f30102039430b933301f21a047d08fac91171d2c0ab86f302aa094c0408293052e125440088b9095a36c444583e3114b155427f488b892a36c40ab80810a4a0204072855111151d2e11a823320561b9612981a28b4f020412980e51fba280a2cbc3b527e24a8a216c5a72c11066e2169390821304242cb417382e6066a04dc745013519e616f8e848a331d2c28c4425826210922fec0150bf9167e1f1867880672694019449190261b92058c0b109210dce035837283bb00f42cf411182220772422c021108922861148f1a874f08d41d3488ba45228a20c1c1830a15221e1da8afc90e73e348d5485b8a9a238a417c6a9181d0e9e11483a68dd71bac1a346cb97aa0d9436546dd88260f94bc3899b06421b742f5959a900b0cac1a18ffc8f5b0d5c083832904ed1e4ea4a81c08ca3430c32890cc884b156c8569698831f26342124005831e3e340028f908ea72d847c246a7abde5902043c08710b901be03780d92d4119e69eb82fd06e654ea338c3d101820b32337c6b3049e289ca6b88d508d62612312c18b00a9185682b93dc8c2350e4a1981890dbd182e176828e8b9f173c9aa82c705863d122fec021015a286a1d2c7f3074a38b22f7c2230d0d0e0ead18ae507062a722c5c54300a9161e02a8345233901f619f833900f916061a183412015154606488ef04a60794934865a8a5f00fc2ac8db321a61962295c6070c1514567a58f508a1f036c12888132cfa1aec466864724c2587c14c42dd8d66213c42a9261129e143c16e451396ea568c54c838315c5143e13a82990c8e1b5a271d2d50e9a246224dc739260e5a3224bca8707022c2222bcff10572455a1c8c98d072103b69888ba0800b0cac7be4003873203b424c800309de6132001c0ed000600147c8802f1de10016002802f00060e64076849b093234a47b284ef27ee3e3c25e8f8b2d3a002629e8c12800b) (q (ReplayFast.packedGroup 6 0x2fc48f588cd117e235443588d1116606b4535825101ca07640a08ad102d231240ca8bb706ea56fc4238c38832b47ac5c588d510d606b412881d90282264c5684169835a5054181830125be2eda09ec697017f59bc82d40a5869e0bfc5c5834f17e20f2c0ca8c45069e2fc44098a6b027a06145c58381014a235446588cd04a20fd45038a0b0eae08140b480bf0d02309c358966f28520374a5084db09b21104301809f005611346e28933247e208c0d896ba817f065405f80f30d8a4fb4152866d05064c7c1354205827a02fc61c92dd040906561a78bf1027a2e2c1c080bf032a0f2c2778205988a0d3c5f8881314d6061405288d511961d5c3408c272cde528426d86030be9065609e8bb7188a0d3c5f88813030a2e2c1c080a511a6252c4678955112a235443588d1116623343a093ad06c209d40ca8b1b02820f3458d8a6b04a24d9434f92f4832b0c045c58bf110260fd49eb8c490ac6081461e8195257508163be84430d62309cbb6819585365aac34b8335059504f65688205163602fc622834f17e2204c535936501ba416a05fcc4514d60d3c5f8881304a22e2c1e5930711aa21ac0088ad1040a2c6c34f806fa5fa17349b2401194d609441e5930711a6252c467895511aa21544688861181a204c5038a0b070201d4573806f205e087c06b869f017e06540ad813d18920044b5590131c26181438a864b0d5e21da1a7c85911122b441a78a6b11360574568881d188a2c6c5c5814100aa0ddc5db82ed16921acc06d849f12ca49dc13a97890456105c14e8bd707c24e94624449f9716057458d8ad1028201541bb8bb705da2d2406d83fb0e9230e40b4881d113e089c0d681af17ae30f44229249194619b44ef94cd266e2b3c3428e23093e1b1a44dc88910b205745358ad1069e311458d8b8b028201541bb8bb7106e55241768c0d04ea2d2403a8dcc9117130c4f44889988a207417697871be22d244448bd690b321641028bd710b237c41768c45169222269698c4890b32c6c42c82ed169231247ed8c4514d636645eb486fa67e1dccbb582a92599216662282ed16921accbbb8a6a87b705741ed4847aac619b433548378cda275a418cc1f10b22b821d5c3ab15d52016011840c8fab49440118d968f7f2eec1d847ad908e21c23b7c62b19051d466f694dd1875145602f8e1e88f73a2c54943db87b63b221a7c24728210c2e30d847b2925056e22286c30446205407285c7069e1d2caf6851502b60c2c2fb85eb114a377a185c22301ca1d2c222830b05511d2e3c387851b551ca6011975a8d0f088c34382010e451116072844504460394333865f0b8e333a391c815177e5d9a387cd0d058e2f62361c2230de61bb42e38d29121519ae40a97cb2d9619ac46095630e0a1cb41d086c12cba4d8491581a08cfb008cad340e9a456254c0b0812d01d1198612d981a8947207425143fd9eee47121c5c10f0ab108c6379861904620e2c332876b0eda352a1c5c6f31fda1f1c0908722846312fc379866d09fa3204a56823105fe0a5c149806b01ca118c30c838b07fa3e4c33e82e30e0e426c943815d15d606141be90b11e5e44ac5f7919087fb1bcc33694ad0f7a0ff21c5c6f30cda52b43de83fd0de619b427e8c81295a08c417f829300d6039441886190c8e3e4c33e82e30d8a1c14383909b250e2bac3df8803071626a45dc438ba32e464429b95e885030ca41aa8281106e0e2a32dc023120117be25a84ec8bdb008c0d045cd843601b40ec813b0341172e9b189448b6f3f4486582c723b1163601a848986ba0b1c7d740999afa4f0475a858c812b02642e684fe806b122425e8489287a483c01a846b23fa471408b8331030a16dc7fc90f7241a02541ab8593038214fc0e987d4812b1224a1e920f006a11ac8fe80950b96139c2f696f48b970254244943d241e00d408b846b23fa0a54198819901ca017c2db8ff921ee010c44b8934806b43dc2db8ff9006a1224a1e920f008602548e2940105224474af883eb0572164c7c6915d02560e7419083a701620c6c3a6883925e6510a2dbc4c1091347d42db8471091116de87b91f5007a069421788dd111e0a5c14891c5241e4d1488e4095a1ee025c04a8489852e483a04ac09523ea47143238481280247f4458948506ae3e3404894f4812b471404a846306621224a0091fd241e16dc32b893311ce2244148911d21aa08e4a30854f1d5a481a2dbc60f2c5d169e6ca8d7a8b2b0b9c7684563a3de2e2a28ac56309e614522b1c8150f762734072930083e707cc3f345158a2a2224a7645498c6e51fa28ac775102a2304b8945038c6a51fa280c08105fa4bb2271c12b27c2008c0b044dd8eea2e5225bc81504464b6a256c41105fd09de13b87ad06822012252cc9b1729128e89f8776892703b436f854904fd082601182530411111611188150b8e1dbc48192cc837b06f404b8be3088a56020dec253004606f404080e50339111622281bd08af008c0f6c253072607b4abc444f8046141a222c1bd0406081404084c70bde0fa20dec023037a0ed45b9844f1236232422282051796115c5fd85c32afd115e92693b906024b7c5d3444f97e20e6c2d58445040a2f2c22785c317f5113e4b6859517ee1404b65444597fe2fc496b84338046094c50e43958d620e520decb73004649bc5f880231bfa06f412993f925d6) (ReplayFast.packedGroup 6 0x190468544d9ad32156cae544b7a70e19da24fd7c9217d125e1638e59089b0cfc1939032883f472c8f883c98f8e276a1dec0550a5a15148dd4197810a065c0cc804101020a4417f84ff076f020407280f3112e5db21d2c81510dd058634186e701f104a6011812900820584010922b13262c340408199032e385c07283a48253008c0208161004206644a9808101ca1cac39684f702521ed415441298102008c0cc81971c2e264c586804112a605840948d41256602c21d2cb790606350419d82b30c662e62181cb790dce5b4212ec02304ba04b4480425d84ba023401181970332025c074975e84bb025c17b42318dea20820cdc00f0cce2074090819b0bee107a0cdc19b04ba19b437984ff0cce003c181881d082e08b4090881d11820d84956801d04610d864bd834e8607003cbbf86f304ba13fc007914d1c02207420b822d0fce04843338231a67e1dcc20f8ab1040f128427641e9933e1ad20cdc1e904620d1ca1e914d152e130425f819b159106ce0458a83274104f65768561070a125a007c619027a1bcc0d982070242003c39a93910e0a2a52016c4fd027a00b4adb4207827a1bcc18184fd027a1bcc14981b32a9208c401687130c8e297454684ef040e2ff45de83bd18bd081e52e820706c2601ca6b4361840e535ca6d87e306c230ca103cbeb156e2ffc5d38b1f040e257ca03430399da273a118c1b305f21bcc11880e5027a003c30c830287431cbc2fb87030e0e1422118c819046204f4379800f03660e84957822b0ace1fec1d243a1827a1bcc40c82ed0c3233b42778e1a836704f401693fe83375d4c2d3414b8f125be209ec6f303660a5c0a589d1046204f475e83b709b2158a0a5c65f0ed61db4016819b02962824b59419b83360e840d9865f05260a5c33682310ed61db4016850f03fa127c70084b6874300b40ae436d8d762fc20cdc555089a066c07283a103660a4c14b866d0462186427f86c10afe1c141a7836d098a18421b6c9a9098218420cdc44d01ca0e8435685550cbe0a4c33682310ed600b430c984d02ba1a1c504819b0e6e0db4382855d1c024bdc26b970707911576016864728a6157491b958e8ac7064c0c682bb1de9157652e85912ca1155622684d981ca356c6c087051cd20a5c646865f0eda1dac0a582e3036619b4118802d05fe5acc1a7801514125a5c4e88b77058e061a226c65f089a06cc14b8231005a0edc26c84d70a1f50e40c99432889b19b43b5876d093a052a1dbc1b30cbe0a5c3368231022a12746ae861085ab05742d341b38cda1db40168647089a0ed456e83b705f20bb451c84ff151606cc557978707c22a1416a8ae0836706cc9698d9915b62b849a78a84876f19b4016844d15ba269c1da865f052e1dac30c8647156e0edc177849d1516175c3bd863327be2aba1dbcadd156e204c4d38a390a1e59f454588d3076e252cb528ae089b304546a044b78ed61864afc8c972eea0db41198cd91ab64daa226c65f04621dac3b6844d093f33c456496b702951136336802d089a608c651444d805a11347008590889b00b422682f90b2111360168a8515ba048432f86190c8e28e416a8ae10e5639a44f280110336050c54b8d5b2a1e0c941ff42d585aa404c55b42d585da4cec5454143ab72050c0a28af0827b18940d8402d9c0e0fd43798619005a04f431b8deb052e068401182d52d9648ac7ab42d58c3204f401686371bd60a5c0d090eb0102039438293811b02497c6ad84ce827b381c0168081089a1bcc16a813d18050b56016844d052602040728619093e5dcc58682d4893f1c043c385d685ab113414b86f310ba00b404080e51cd233b411082d4889b0a5c42e8023005a1bcc1498665260a12dc24f844c896f0a4c3798665260a2c3432f876b0eda43ac42e80230102039430c825b044201c41f7878f2f5a38d224fc7f504622c341f883af08d23502226c6f30cca1db44c6938285ab4acc27f855505a900b63368733005a0bb437988190aba13bc68c4441a21a14a4888402d805a19b4283808101ca186411893d327223a9c93983f580460eee9349214805b141c011802d10ba04a4480402d8102141c01183bb0f821ee449f83f501ca514c1f382e3054e00b21fac66d0c324f4c28383cd804641aa1dec73f06c10eee3368732876f1cac253862e86c31da44b18b9e8607516c47d42dda6ae0ffa080c2dd0201081e358820684d71c94801421f8d66081e40786d6836308c40d88f3682d73c140b5949883633c140d88205858e3b7a0d8c23102d63c120cac4c51e6905a626084bf293104f60728e6907421af427f40fb987e1c340968e8a814b0bf407291410bad00465c580a517ae03ec61e81690022056c1118c45069e2fc45358251076e4c1c46688bf27721f845db40fb802220540b4822302b602945eb8a6b069e2fc41288c45096e0ed498387e10cda2e2c4688bb7243222cc1ba95bf187100461a78bf114d602945eb8c49135a233445f88d510aa0ef40b4825117160044129802301f604f45db83032772069c61e85c3040d04f696f817506021b94a09806d284103ee0b48b8b014a2f5c1a78a6b17e202ec07d8993176d03ee01189ad119a22fc46a885504a20c0ca15821b187203ec036971080232b445c5834f17e202941de8c4914d6311409e801082d32c6c622834f014a2f5c1dd869f1716))) (q (ReplayFast.packedGroup 6 0xbc476841b78c12194a0d6c98f25c5058e1af94a282a3200c1928055068a0cbc84e410782a242ac007810702a242ac25f90a1213a0a5c78182f3052641e20a8c1b7098e181c0a884c321521aa43508799213a3df40b187c30f8e1eec083875f0a8e216c4628ffd11c223741a78943111e1c7c37b86f9214e04b40d684f90bfd06b632389cd0f0614246a7907882c73df484f82bd035905460b18107097e130c0a890a10a8e42a20a8c1510dda57540b181070c0a12fc26184b3098e02d485090a9214a3df484394cb0cf6236c91f949d28d6100485341518dda57540b181070c0a42743af86471ffa09dc7ec8d2903aa12fc26184b3098e428485490a51efa216c0a881d30f4a429c5a3909f0236078c29141d58a9a152c85084c9215106de25f90a0835b02d48434163898e3df430e86ed01f2421caea82bd1cc6427a0acc1430103012408b82532efe103496f819904b608a425e8081090a0f0c9489733095e130425f862101ca1f540b1922b009210342428299051e4634c23868f20d62bac84b8c870b6d045e08b850702b2012408b844f12a5056608b809721d5050ec268049059e1dd208cc44b00a9045e08b8775309a188421c81a0822f186cb7a81a1287a176208ac1ad044d042e3fc971e81ef17841ff40c7ab0e11cc3ac40c580260562061c3cb2c39006627e8018805b057402a81431549006600c80812b6e328c40a9563001e230200cc2f9018e006408b808105fa00b406180c50b222ff427e84f308b21a5ca908be2818b0be460040c3805a03dc1c08b9701ee093c01683d3018a13cc06140f7810200b417c8591010213cc27e802d08b251e441880c70032045c04080c515861a5ca9040c581020bf4970402d8216031401682f907e202045838ab707b63002061c697018500b617c8081018a57641ea81150b5613cc27e83f101ee0bbc01640f781020bf437f8adc805b03dc04082fd018600b434b8ae10cde2d4a062c0c5022b006406381150ba61342062c5ab09e613f408c810b01020bf40db80c503d21c740ea8add072a2b2a0f4c2f905fa2a4c6228bf10d2e4faa0eac14500a906de08a80c704022b2207bc2fd264e03da08cc10b05f20f2c1ec8c00821713f417e810b081e13cc17c80c70032045c08a8037023206dc6ed82c70032045c2ed41b795920fa41d18b5d2dfd042e17c80811d3a0bf427987d116e503de17c808105fa2b0c5f18c1f183659c42ad40c789fa020406380f713b627ea07bc0c7022e57d435086a90eaa3adc063c75501ee205430b800f09fa127408a82f9018e020432f977b1a561d1cab3803681ef130c00782f9018e006404080f702ba57641d6800f0c8e006417e847b1d160db462240f785fa12cc08c810b01ee4c540db88072baa148a0dbc4fd036e1d540409717194506de08a875505f2020437484f3295e279a07bc61705fa0d7a061c2ef018502e61dc932280ef039c05c402d98621a5c61a401985f2020427e84f3005a51e4b1084bf022e130403b94992866006423684771d561864a5e402d85de01dc00c84c1097e13f408b80f70f3206dcc2680552932062c0168ac508ee3aaa0dbc4fd00ee006434b85010f320bbc25f84c1286612f43d187751142186cb7a872681ef045c25f84c100ee50cc00c84fd01ee613402a9499013a0464016818b11424a0c755829908ee336c3e08ac481ef12fc2608077286609b425e84fd010203dc18395b681ef13f4062c081251501e632f877480ef01dc00784bd00f20be406284bf2ed65a7400c8081245e1a5c79140c581022a3203bc11705f201e400c84c109e613f40408077158e0a6433185d1058e138203bc11705de01e426084fd0eea4a44310984d0532484427984fd0cc6006426084bf022e03dc33b8013002a0a3c90f85f1102a0ac4398807680f313f427994790102328a03bc08105fa503441840198eaa006425e84c109fa02043ba984d00ee454ca239285036e5cdcb5f8ca280ef045c03b82ef097e13f400c8775309a3af417c8081150a01e455b40c386b216f203cc4bd098212fc0ea83b509fa0bf403c8c1b26962d0203cc4bd098212fc0ea83b505f2006403b84f309fa045c03c8459245e4d2c9958b4480f3550476c846f03a6418a00cc2f9010201e49ff807905de003c03b84bd098212fc27e81172d2e5c9c00c8ebd074a5dac37484fd01025c9c00784bd095e2a2406185a10bca09dc54b40c38102576400781190216191c17e81e90dde2fc203cc0770102608c2c8407780ee1d5c3aa4077897a130425784bf09fa045c03c984d01ee3cdc8da8fc9237e015404f802b03a6030c426884b0f3621046c785a3268e01da03cc117097e3cdc2608fc90056471427984fd01ee106c8e190bf0c260ae489b8619235e11b402980791f0e20fc04e83350526239c8b59109018a28948dc4619898212fc27984fd2e264f2431b95c305de05fc08c8d031591106e01586050f3a106c8848663235d1846b258c4888df482423791f68307006c01081828beb584465082c72c6109ce4da82731375174eaf580368a5f01242e9434f804604d2188c2f9069d04960928310821f043c29745cd85ca0a3a2d3c61b1bd5159e29e8bb88ac72014a7a45618ef249a426b455d863e2f5440d95d48ab7093c35345558ff2400c2a290de8a5b2b243b387208a1342ac23390a289ef) (q (ReplayFast.packedGroup 6 0x11741588499016d051636489fd049e085c0828c0d16fa2b0c0a2838100a9041617d802304a60414067819d22f1085e0d7821681ef057407b421785f60bf410b81af0301093e17d8be2835f1b0c58882fd049e298c06d82fb0d860b2c60c83a7035e030499085af18190e9e3618d6e872b1adc203926311aa09d442a829900da4992165c6ed05e2206c0b387890b821cb4aac883b01c60f9a133c26304ce0b2a1adc81d06b50e4eaa7906a86f74f5c1f1837304f50db62d9957086bf1bb4bfe4359801e0a62161c2c505863f7a134c37b15a22e941bb8b70813f111c495408180460e4a015c29120f9002600484bf219d002601580831e0e02041ff8049309a5a5c13e8477097a4344348800921950206015808121a2151409d84bd0982432c10697eb06d9020604086211ce604ec0418f070b560d62004c27b0011020625e90ca805712f40418f070982121423c90c500a6432c348839500921d3c863802b21a25fd413d853d0f42313c04087f106bd00ae7c0809f01063c1c015852f213e1f5413490c8872b020c78384c106b10db634887130f4209ec590435f8a3618421acd7eb041a0ffc865806d0a7e062c23e42f58fb61a2ca4f93a884d3149c134427da33609f48e5817d07fe150c13e91cb02fa0d641ff427d81063d0c0be81a107fe062426083ff097a475c785820d142105f617a84c704fa47740be84c1239505f62148c3b02f909f61af872104fa0d7e1af84c723b90d7e04191cb003205f4231810c86b316fc866417da19a05f4750432f9bb213720bec17d22890bd6390827d816a21c20bec42d015a433413e804523360c9c1a0917723be33f41d38b0d02fa32bc96280d306e64b9c0308281814e35c213ed0cd07fe0cfc8cd425d808a19620a5c0e5007e18b43df411d81ca0a5419741058dda0bf41dc40cf819e025c02b40cf89f60cda02bc337019e04140f686f30dda4f7413e881b0502015c12e814b029e0cfc1ca83b5052206143ba811d0a86513c5be841f058e3e92140c6f3020a07b437693dd09e2033c19b82fd0046010414a819907b60db415382f507cd015e37686f303da09f41ca810506b20a44840863100ae4f7440d8757019e052c19b818520120a0412e81b7a1563edc163918a820b103c20081b7019e07b40a5833705f60214178835f020a1bd412e82772619041617e80e50dda0a540cc89e306762ee408285e92dea17d2207c40102961bcc0f6840f05f6089c376835f05f212f42b380ec881f06dc0f686ed0b1910060db81c687b7278c1b692e71cea0aca1b6c9e31ea6340a0dbc27d03da033c19b82f1036e553c17d86ed05fa0db41dcc44515350db61f8944f06d909f617d835f06fa052a0dbc2f1066e023417d814b05fa09f411384f1036e008c0cc8d9e836f07b41cc944f036d09f60f686ed0de6513c17c41b783da0a44379839504f9053e7b982c720e10476376803907720b1c0db8da3023a446c41a814f06aa177469b41b78dda1b2488181b723150ee601c86ed0d923394a25811d1f2a3edc0dbc62b0ece06da1afc291066e05d4bc4954905ed0d668708fe3058e47ea192c25b178d09761ce888503eb0e742c140cf83da0a44379814b066e207c06781752f125d4411383250dda07d2067c337019e0d6412e8129066d0d6619b881f02960c941be81ed066e1ca437680330de658a4390881f0522052c3648757072a07d46b783ff1aae1e4c32841f58e4211c42358fa5298e4792067c1ed0dda1bcc390814b07d61d7c0fa86f30dda07b4390814b07d61d7c6a0833705fa039414a81990eea278c0678210864b020c19b881f0dda0c94011984d097a09ec1ea432583da1bb437a8337103e12f4106944f064907b626081ed05221bcc19b82fd01ca1bb41ac81752f124c6c96a84b52612188c1af83ad82461cca1afc35903da0a4419b86ed0de60bec0a581752f12089cba88f85209237b21acc2fb0296018c1be41ed807e0bf431680ad0759052e1ac803f05fa0cdc04280e503da205c2788551279a4e740a580630dc60bdc0bb89bd0c7d07b61ac803f05fa07b419b82fb01ca1bb40368551279a15641f682f109e2018c1af8795098a61442ce9689175222d43d9435f80c61bb405d82fd098a4eacc28859d2d122ea494a88b5176907b619b835905fa043437681ed0af10d661ac82f109e21bb456486f306be0cdc450922d1072053498191a10b1630321afc6f306be0e56ba3948886bf0e54376835f029a3aac2389302875b0cdc01182fd01ca23ba1cac35906be1bb4178814d2a9e2b2426892812e7a30321b6c7c909a10d7e19b82fd0046010414a819901d20bf4086833703320bf414a804101ca0d644f1821103720bda1acc6ed28650cdeadb86f31362328a13ec6ed04fa4f72197c0410b710c9677c833684fb1bb4364827f125609f41394307a7ba11ac49542f984fe11c49ee42ef84fe4f7413986df0a8614aa086c10d0b890b3e0728e5f262a53f2086c023052a04349e642bd8092138a136c2df28f5089e113824f85e22d02113c24f2046542411381750d9227f406d8be304a24d94136806d010a0234919885311a61ce41da8b11004622bc477426d849e408c06d82272a1205d45f193650dca2c42127c2fd14c5089e949950909e251e207aca0901e907a6adb91f905ed078e06d80dd167907565f493be83a7) (ReplayFast.packedGroup 6 0xaa20ebc01903ad181e072889887e700641f9460581ca18ca301c0190f95180600c95688bff0064536443d803210f2267c019099d179607286488bc3006436d4525803214922d8c0190b61043600c810c8b3700642cd45dd80321a8a1b9c01906e5095600c82548bb30064bfe429580320a521bfc01906fd174e00c8fd2884f039421345c5803232a2210c0e5084116f600c8b2c8b730394434423781ca08da2dbc0e5105516be0728ac08b47039480240d38032034a2cfc0e51ee916760728bba8b1b006480a4579803260ba2b9c0192781159e0728eb68abf0064ae4455b803223ca2acc01919650cc600c83308aa30394746428580320a122a6c0192a61152e072882e8a8f0394980454580322972123c019048d150e072909a86df03941b7453f81ca6092282c0190a0914be00c939c8a4f03943c7452380324a5a28dc01929f9142607286d88a030394682445181ca114227fc0e5113913f60728cf289f3039494e44f380322912275c0192571138e0728a2a8993039466244ab81ca32fa24fc0191b51127600c979c88fb0394911447b81ca485a237c0e5095511b6072879088cb0064b69446181ca44fa22fc0e520b9117600c947488b3006451d444d80322952225c0e50d81111e00c9538888b0064938444181ca1ff2107c0e5041d10e600c862c885b03944f042ff80320bfa20fc01909fd097e00c825e88370064524441980322932207c0191461009e0728026880f006452c44018032295a1fec0e50bfd0fde00c8a4287b7006453343b9803229da1d3c01914c50e5600c8a7485fb006452942d9803229aa16bc01914710b5600c8a4e844f006451f4217803229e2072c01901c9081e1fe90c083db0f7c910978683c7003c3bb411587ee04520e0ce59089a127a0c7d84d02990486816846508e2418208fcabb0ae62fe2025c5f108be081a01ec01901ca44fcba382068003000404e8083003209f401e84631bda11c46ff8295064e5d3c0f6403d8082020c08f86ed0c3a00f48cb9191220e14a4a0588db11ba351c4738907111e08e4bd291930eae017c4ce94ad23321ef44e6804b22be1c1ca828e3901d5012e09094311246153c8ca846109d6063a01ec04101060c9c025803d019645cc88085290a55032e020856280971874376860902424724886916f268a2c34383950512660d4c44886010196471c0258bbb1972351c213411f810647348ea9113007a14a4295919c8003027414881c104fa020c08f800108e202d42639094800300048cb86cd23210006304876703c644349a295f11266000444880cb06a60d540f6cb0d22dd078e01e8d312be211020e0c27d0106430c864907d08e214a431590b10ece36f208fd1cd23aa14a4698409d825a010432d9434805709f4031808307fe027408f90b10f6200aa08fc3ff04fa020c08f81ed23221d9c0c681c110fe22ec148910d1cca078c8b741ed87fe09f4238854305223a440a881e3816a283208fd1cd1162467204ec3ff00c6020c13e81e3013a09f41ff80832b1a047c0f6802ba18600ec295802a83db182441a409da33a131c04e41e3a3924324458919682af061416a406380c607b42e7406380c6130479d8f0705b20bf2031c06303c643b2031c21705ae131c7a28063044e09f40ab80231e5e04d43b3824f0d2e30820abcf0705fa018c00c83ff06960ccc7a381571e4d0d7634b824e85fb089c2608f3b1876383a16bc4631e0e130479d8e0f05ae0b6603e8f2e85af118c2608f3b1c1e3c1c75f88e5110600f4263822704fa018c00c80451e5e260c1938f471e023c9c0ab862c80c7018c7834217844e130461d40639e5e018c1138019098e3d1478082d71c02131496282171e810b5e11382cb8032463a113cf070596089c79d42cb801e3d1c7838f2f0a8250da127c0e1183508fe17f86e11b7108be20c927f1c61085e13e83ff067e00e4b07887b111e183c1178a2d1e8e3cec31082171ce5089e26084bf1dc20b1c7a24217890a11e413e8f3d0ece195a0f1c1a121d6078c26381ed816a3b720f1c5cf0fde3c020e3d1c5066a45aa0d7c35d0912261a0a2c4c5028906765d080e0828b13ec37984f10dc613040a2819d0cc6015c14c419d8dda55643c4881705e21bccbd4878526f6038403182fd01ca06bc14886452d2a0bda0a2c6ed0de61304070819d1216219c02b8de7028a1bb440b82f1033a0bf427882fb1df203240fb81eb301622e4813419d8dda1b8c26080e1102e13c417882fd0f7206742cf80c903ee07ac15681c7019e06ba0e3c98b3016157a0d7c6f30dda379a0cec7b905fa205ca7e8ce100ae03843798ba0828b13ec11f40e185e202de17e8a63168202dc1278405044e03841da86f309e23024128839481c3093c20286ed01c259c46b7859f07962d9a070c0b7049e101411386ed01c233c2082c6090c06433a070c10505360bf405b824f080a089c0a288cd24c21bcc13e80bb0d9207b485882991e5e1824017827501c229045a18811209a13c40f140e185ae0b6406d80e10c4e37420a2c409080e094453241058dda3504082824f080a35bc05b82270dda5a3a082c0b7049e101411386ed028a0abca4f81050dda4e44a114145816e093c20282270dda167c082d6712d1d02de0d786f309e21b244fe86ed05e20bf410b8105028a018c50494af2782071c7118b79309a))))) (q (q (q (ReplayFast.packedGroup 6 0x491c37682e7026617dc2f584ab0b3e4a4a099c0bf003a0a1c09986a90d420ff2099c079063a007405f82e51aa60bb417380211c8604ac09780e5004a0684923825f06be4c442b291710fd61fcc9e591431a6a01da00ec079017e0074376813281cb007437680e502670bfc14794a70be605b4b3540e585220a4c0958507003a008400b828705ce0bb41728d5304be04cc18e80e50a32133494c41338256141c07880211c8604cc00e9247063219fc27783b5038a45c40d98a8d041b1bb434883bd188a56d44f882d8838b12fc94c40bf898e02fc012835900ed02fe37680bf2efe003c6a3973305520c0a05fc12b0a0e06cc0958079248e1bb43488505076a071454683bd2b6a0b6405f9522838b1bb428284111aa60bb4277860080f31bb403c81c5041a0bb41168255059e0a0400b80210626029c84887330fd6141420884ef0b790b3e376820d05260d946db80f12bca352c2098504850303c41168079038a095419082812f12083495842818dda03e4b35823306ce19fc2098d4a84ab1aa435083fd05165674115812f13e508b603c81c505da1bb4aea8317062a20642778d4482db130c0b689e8841b025c92741c580f21bb42bc82ff045a083404b850710ba4c6c0ba86e50c7603c4120874d038a38e433f422d8dda0bfc2bc861d0e0e0d6425380910fca100c12a8280841b1bb42bc95492efe4ffa0e2c3e707e20c543c586a90d4213e43e189a107f906ce30e93d280f3131c03b80250c3a003c38380791b7e36dc0b0c6ed0af20a6203cc16d053101de37680770eea01e499f86170526151c255816103665e24704823b099d06ce376807700f2151caea8775267e1574923808b002e03a4b4b836081d30a4c29b40e78d064b9c01286ed05fe4634a2e808b2742068412f4077816a0094376807701ce489c07482ff30564a4a074c0770dda37c4aea80e9120a2462074c6ed1be2575412b84c31ac5039e03b80250dda039c6f882ed2cd65754a3f91490531039e03b86ed05fe039c30b829319ce38f41758b1517a1039e03b80250dda0a642e980e526fe5754a6f86e513f5039637693b5063a2724aea87c324dd01de01286ed00ee5754a2e87850e16130c14c80e501ce174c68589fb10ba06841d893b481cf0bb44f494a681cb0094376807728ba0a6438885790fae493c949407780ee039411080e9098660c4073984081d3009407282ed00ee0884376966b28fe0a648a480e7064252443d684c30c51039e99e929281cb01dc01286ed05fe0394b35947f053214cc2bc808a81cb1aa42619831094e2aaca7f4077804a1bb4a8f8ce7053201dc2ac83e70af20fc42e982cf0f161f0c2a58e3280ef104420982ed1c520a2c1b289bf01e20ff2012c6ed00ee575414b802518ce0a44073877501ca071418f40e7804a56f4106807701ce0fc417693d908260fbc63386ed2cd60a5caea861d19023444acd8db72e8e0c7c29382350bb1039e10686ed00ee5754731820d004a0a4463380e50dba14da072c2970eea0094106809904ee2fb2012c0250046094c0cf89c509860e6a012c0250986083403b83ef045a4c2c64340258986083437680772cd6575414b83f107de0094640841109e62e5410e88252a3e067c12187f70082039c67e402588221bb43ba92911b6e18746cd8e4f0366009410840778dda107c03b820d0f761f0c35086a909261b1402f855080ef11bc35486a10dda083425684c3011a021411684950f861f1c1d28077052a15fc27e80e909d203922bfc46f0dda023403b8495117901de261820d0f8e1aa437682ff2f8611bc0468085095a2a0c07784fd098e12cc03b446f841a1bb43e187bb0b5e1f1c4fd422d8dda107a106c20d0d421aa414b85670afe0884adb420d8dda59acaea82970c5e107c26184c701e202d41068631046a08b4079846f05fe312c20b881d0f5918c637680f10d5602d420f8631044256dc376959b007a20746a5463185fe0a4435f462f80821bb425980f12b361bb404a82210afd18a65c884f3172915fe14885378dda107c05a857e8a1b5f8474c44f3a37a1d9c3b0920a85ab13cc286838106ee0b52249c6c501e60d7a1edc4ef07b510d63d184c51591002600490c285eb553c17a43998e9220740f142af8dda0bfa107c1a102b212320f7c3df04ae0f9434880cf0e662de4188875705da207414882af001e09cc9ee8493040207bc2e183990dbe1fdc107944f0a6e09fc1ad876f0f2e0c1a107c69127ba1d5c231876f1f4610d410787768a6f1a44a278c6704fe5cdc29b8f89058e0aec7d3449387be0f9439982ed16f20abc34880cf06220e6c3148099289e124a160d08705823df2314c69107be0f9414b8629086a5b8c399462988c6134424092a1125650cc9ee80ed04fe18a43b3853b1b7918b612d809724b909ae128822683bb1cf40ee826a847f2a2c56d8e25155d006600c823e86f700641bd435f80320d7a12ec01904b9052e00c814a823b006408e42cf80323bf20f4c019059d039607281e881eb006407a416181ca0582286c0190a190c0e072830286c300641b044a381ca128a108c0e50421004600c8010810f0394043462581ca19aa30cc0192a5d18460728660874b03941d2460981ca1d2a0adc01902b5026600c80988417006410541b981ca06e2201c0e5080512b600c84ac812b006404a42a981ca) (q (ReplayFast.packedGroup 6 0x2944bf850b0e8e006c04181e305e213ec05b401b82ae018c3a2827d0eae0bc408283590ad2074c8a4801b245605442c681a114f6103c4be80c11f9d00f601e804b801e5cca01ec03d0f6e205428585d70e8e012c27784bd091a4b8c1ac404b8f6e20542858747007a061c04782230f92020c04b815d07fe1f242e096732b1900f60c387b70f921cb41118815097a107c22f850b0bae1d1c0f180f7009604a4541803c8097175c25e850b0e8e078c07b8461034243ac915804a83c7078c6f6805f1875061e395872d030e0a342259589083d0836957927704524e320c3c7b70f92061c8a688150a161d1c04782230a2e0f5cb2441878e5a1edc40a850b08c21d1c4bf87c50f92023c395820d043a2b3434697032ce612f40c382c51a2508761118aea841b088c0ae87b7102a25fc08387c9033e0ebc575419f845208cc11a819f061221720f1c4631c3e37b2047c1e3102a08340fc897f1716023c5f88375176d023e111808f2456078c40a820d0a161d1c2eb821d09f6004210ecc0d1c3e61348d0408f8446078c40a820d0a1600b42eb872d03421d1c3a2821d0026023c0218ab12342303210ec1a10a0e303433b946d23410836395872d051a00420e8c81303a107ee3a38e6f08c107e617d831083c71fcc40a81e2838b34d40fd84d080d305d403441bf88ce102a07aca8301e906e668e80088367503c54741ad82463ca20bdc023108505b64458df2826309445f141098262136200bc017037102ce059810882c700741124035806a3d820b0c01d06f5054e00e83e51032494a099cc0b04ed041e09591da81f31bcc26740f582e616e2078c3c504dd03ae02083f281d35f1c3ac40e788c61b1420f40e5938a07e2062c17705ed02fe292841f0b4612843c040b5962203041d340778eea321c2798c4680d712741358602804b02d401b401d804a118c035802b003a12fc261848b0526131c05a8077043a00dc7c697c7020e064c19590df20ea421203bc02500d6122c015977f016a131c37684c309de1a445ca80370eca10645c98b850d6203749638af10cfa19d4c1184a4804b01ac30b86ed004a01dc71e85490a06176411d90eb2bf501de25f802b00ee207446080bf0dda130c07d8310817f1bb4015976b267e0aa4aea407781d201ae015801d018a486c0358077003a02fc00e802b018a01dc03586ed012e09dc04884ad09de03d2062c4bf00ee118c0158775172a275475084c7016a00dc28682b9105902fe25f84ef091a06b414c407780d61bb417f80c5017e01ac01587750dda00942568413053201dc5f640c5817e00ac3ba80c504422fb2062c06b055d02fe035802b0eea0074376921b04ee009417f8299095a104c2b680772bb602fcb35863d09ed02fe14780c5131101de376885d249e336cba6817a80d701ac012806b00561dd400e84bf05324634176828300ee3d7c2ed84c71dc6021c5ca80bf151a3c4c063c079034102fe3ae8de2810f3e340634077853209d40158775003a1bb460d950900ee486c13b807909ae00da03cc85d079901de3ba9509172a2dbc20d8b5b04a257f446888b328062a4442e81a10046221c8358dd880d701ac37684bf091a131c27782ed01e200ac3ba801d231a0a640b092e30b2a01dc90d8505065e148439483aa80ef1bb42a5816280d702d4259802b0eea007426382ed012e0244148853f151a00da015c3c90056003c30e801d0dda01ac012807710321a84957822b05da47b403c8cd11a3217842ca829880f3187401580770d424abc115806b001e159c3da822107fa109cb5a929280ef12fc03b802b0dda2074a564077803a00ac30e86ed01f2108c0358221004a003c58c807700f22e84272839080f30f0407b40778dda107c035c9db00561bb46a3800f0c3a007440c86a1087e4abc2b3822b05da01ac0a886750a121e9c280406b805610fcb78402b8c3a007434889db00d61f1c03b86a1001e159c03c8aeb097e021c03680970522150c54690b1000200aa043c9db00ee003c376848d0bca174c14c40798c3a276c03b800f0d42159c37682ff0f6a1f1c3de801d24aa0ebc152900d037e0ff49be88a90b4901de37689db0f8e007425f87b50f7a01ac30e86a10b5e159c03b8aeb00f20bfcbf18ded139a1794362875080f31bb44ed87b50f7a16bc3e3806b003a01dc57580b50f8e131c89440778d424954ad08025231900760438079003a0c7c2f585f70be62f0c18d86ed017e01dc2e9828509560a4c14880e5038902fe376888b2ba901de03c801d17860c7c04382930eea00940729293034202fc073804500ed039e03c801d17860c7c376808705261dd40729293004a0684011870b0636174c14280e71a1603aa072c08700f2007418f870b0bd617cc18d92470dda2fcc2b28ed10b2a08cc88782df0cfe1f0c410408780f2007418f85eb0bee17cc5e186ed010e4cfc2554087810e01e400e831f0be62f0c18d92470dda575426189e9151a0bfc0728505076a0e741f1815d2eda0832072c02528fe0a6205fc6ed2ba9021e03c801d063e17dc2f98087004a0a64a3f85471155021e03c801d06362f0c28380972efe021c01190eb016a01e4923801d17860c7c37695d509860c6c4f482ff0bd617cc348867f05d60ed4356840d086e1c345dc8c4502a62fc200ec0bf003a0a1c095807901ca00940d08021002e) (ReplayFast.packedGroup 6 0x2fa07dc03901f500f601c803c832f00e40cb42fb80720d8217bc0391889004601c8010841700e410542f1807212b204ac03901290bbe01c849a85cf00e428942cf8072124215fc0390a490ae601c85d2855f00e42de42a9807215e2146c0391bc10a1601c8558850700e4142428180721532137c03928b909ae01c905884c700e458e425980724e9a12ac039155108de01c8c96846b00e4afc422d8072548a115c0392abd089601c95a4844700e4aae421d807254d210cc0392a6d081601c82fe83f700e420f41e7807230c20f1c039164d074e01c8bbc83a300e456e41c380720e520d8c0391725067e01c8bfc833b00e45a741958072288a0c7c039143d062601c8c5e830f00e4630417180722d520b4c42d06d505262c9858121ed04962c5802482070364081411ba18a423c15f90e281c30b84a5140578eba2b4a01cc4fb024a00e437986ed01c2015ca678ba10982046a092c12509e213ec33197dc828b11dc2e741258902015a08dc5d108ee11ac1638f5482270b0c7c140cf87420faa01cc4fb09e200e402b97dc8073198c14886c9049e00e437984e08073033c37980390dda3d74bee86c909e213ec12786630e1100e6379860f058a09f40b882bb0072044c0e580cf019203440fe81eb03ee5f741788a13004e046c0a281252269051606880c906a217c46ba84f10bb90496790901f031259d2089c6f3058a09f40a280398d92044c33986f3058a09f4163860f1f8e0bec0928f7319ee21f4449869b0f320fc430786f302260b1c7e381251ee633dc44086f1007205c40b482c504fa0bc4941848f0396033cab78eed03125dc40a48feb14be3eda092c6c9022619cc0b886f30dda0b1413e8169058e3f1c17d8177036e0bc4941860f091e061c3cc834f0d360f9c49d8941071e228c441812505423fac3ea967e830f0fc4100956f0b5a3fba0bbd4f7073a0d3c1f44145828a4f3a0b8c6f302e20d04193833f058a09f416386ed057605dc8918169203e456c17d81231ca505de0bb814f1fee369c7db4177a4d605e48184171858a09f41638fc7057644d40bc926b2c19044e379811304fa0b14379811304fa1bb48ff86ed0de65f5415b915882271bcc08986ed02e247fa089c11302e35f5425a81688227183c37991b3058e0aec7f3915505f60bc40a28db924d63a5473c838f073a41942f890e5230e33dc43c88a3061a0d4c1aa9117022607dc4c441698de61bb49ee4033a86600cc177416785ba063467841578eba0d320a6c6632b860baa00bc1a10a4205dc00b848d09f6208401181390b324a3c2e487f30b5104e60d08023003a0eec268401788f212f42578017038504b603585ed0a89009600c82970209006602181050032131c0124019a16633548d4930329ce0b1401f810f015a0e2c8c884c500aa072c06781f70142469400c802705c2201c6a991a322c20ccc26a4043895e0414a1e8487031e0a440a684bd0272010c85e90c1217641ec85b82650c5608643ea90b880870414243814d097a04e4260943d031e1dd4148804304c6055c2868fc71f2e3f2c7e08fc50c561e8429e8219058a3f0c041812d0132313c25b82590421055e1638138827f0d2c02a4139820a1e340a684c11f92121c25e91bf309a00d4a1e8775280214f409c80230bfd04e63c6814d090e130404c8ac8820b04140b48f30820b041400e8f36820b04147828139058a018a09cc1390d2249acb054139885201543488f311e0a5264162960b00c604e416f8db9073a3c941998a2d032904e67828f31053206c42fc8d551e62150479c4105840a3c1207dcbb92a1203ec5d08ceb084a4bc438640fba8ba273c07d40f7827e209a071c0132efd03561fe83150a8502de009869c814b02dc052806d002620543b987750de60074bb587cd267e118c0ad81a121d648ac558841f096213b205bc013003a2054bb587cd014a067c25e85ab0ee61d0c3a487750de623040b3851d016e5ca400840b78a3a1bcc008846302b6007400d83b5002625ec0f396110276022c2d8963101aa3e3416380fd15e10296009881511822b5a047c0130ee9012e20c81d116e500f620f84af0f0100ae387853120da480c29c920c8037004c40a87230c121972009c00f007a006c3968013005636dc726804b2522128c93c829905da19e4768874f1909012e052803d0342558c6514013814a004c01e801b011e1cac3968815003a012c3dc83c32ac61ddc23e81fb059659cc64284af1351012e00e801b102a012a052c0a50fe65cfa052c03d044605741ac801b003a48ac40a87d302464b7c90f82ed231a01e2009c01b0e561cb440a86ed051a0294009804ba5221f4a009c72b0e5a0a3427d80a5007a2054af984ff00964d6c009856880971cac396828d014a00f41e784ff0e8e5f740e984f5033900f6025800f007902ce0b88138807b0074395872d2fde11849488223007a00fca68843926a500f6a33872b0e5a5fbc3a4803d003600749bd84612ac64a440478223102a02dc04b815d01c60f8417684111b6a1a3c0598c911351038e2c8815d003a162c98140b78e5a1cacbf78461003a006c20f84a1095100f600d801d0e561cb4bf7937b02461d24ab1808f04460bec0a282f128ce0f9c0719673236e00f419b84a9046e0e4a01ec0970b21006e395872d044620543e487c50f6e061c01e8145051a))) (q (ReplayFast.packedGroup 6 0x1b2c13b40a380c2173203fc00d07ea135c8768e011be201fc0958733243501fe1fa8ece80ef028c1ef83e10a5e146c0068077103a01fcac9860501ce04041d9831517862e1a080c38b191a04ca073c81d001a08cc2ce839f05da22dc01f921f06b209da03fc077103a028c1ef899304b614bc3038605093e10e4bdc83b31c9e2f0c80d4077814601dc1ef852f0ef101de07381a101ce0404051800d07be146c29783e108f609dc14b85d500fe13142608e8b00ed039e08080a301ce166c082c2970139039e08080a307be0f8400e800d0bf204cc0738055040e042c0c5871a81cf003413b85930292274407385552cbe132c25c9742814704140dd97870fd20ec4056817b05da39e42fb954f0fd6380412b812503fe097498a80a32ab5049608282ed03765e1c3f483b11cf238040618d7101c50416082895d1bf202ac1d887e9082e096c876410585da14bc071800f020a207420b82292f5636dc5e1410581c60406061873281c70d1c00640c390320f843c5801d24f21f3c061837327ad030e3c583e102da146c007814b05da4abc11497ab254a565c73c8689053217c46e340a587b20032040c36d05ed01ee202820480eb15dc17b406fa522003cbb5404b9546113c0ad400d801a01d41978a9701022e5c025834f00de0df4071815a80df094c0b984210409012e03a8b73083209440d8881300960ed439c88d510d60cbc54b8af100f601ba025c081172e003403a832f152e08140d8801d00360df415492d529de38b49bd83730b56012c5784081801a01d41978a9708322dcc12881b110261e6480983d30d2e4e8cb2086a7119e1f7c2d589550f561d7c5ca8aa30102367203ac317014a01d45cb81b108321acc06d897925a64e944a28b6b15e2498458c81bb24ee1fa49c640a5836201d45cb8697101610640528b6b07be2bc403d824926d20c5a052c1b100ea0c645cb4075862e10646f88af1049201ec20281b126ce4d0c4278b6b13a60046930878b0419003609280a500ea2a5c19782ed00ea2a5c00880c316e6003441b8b8f0ade2e2a006c4191662036c0928075152e09340d88b95101e04040d88b95101e106459880db0d660fec03a8a97049a056413a81050aea087c5c78949128a2544aa488b324c22d7c93b873f2aae115414d800d08860c040d381df16d505660d88b95101e030c5b984191662036cb3d81b100f61a5c6f88b96820b191c0928e5a8187106459881b10d6601d454b824d0022535c323831f2df901d6061802315e20bb40d8841916621acc06d8d99274a2dacb298b9680231064092810516fa01d454b8011172a030c92f8c68818710640118af1049204ec0d88b7310265f1446a886b018601ec97a9364802305640084125971600ec5be85bb00da0094214803b024a01540088333a95e15ca092c06d02760492052c055020a06840c58a9680230ccc20c8b7d00222dcc0528337083206c45b997c5119e25545cb87750e260d32008cb7d06b62e3c2b58010866f10640d8864716fa10140529013172d0cce336803b10ba0c7c948820f16e620741ad825b0b4a028c94c431f807606c420c97c511aa232c199820f0876136c18f4333880a2a5c197c33308c62dcc0c281b108320814168832f16be1644be288d111660cdc5ca94030aea0c7cab0904e866f10640d897c5119e2554336977f011e1c4c1a68b96865f0814199832f055260ac03681852f6a19d2199cb73036210641268b7d0afa2e540528b9720261a5c1e986472c821f7c91c87130ee90cbe5b981b1083209340c2831d1a460cbc42988d3260e0ed400d96a9172d0cbe20c824d24ca0c7e2778b84863b00ec0824319a5a60c5e1768b30822b092408a431587323822169c49921fa24ac9ee82d304fd0c0e7e48ff91f1e3f7c77783410ec508e671780511dad042e55c8b94813b121c04e89d50eea1554623409d8076118c04e84870b261d843b3810b1d2247ca04ec03b0b26137201dc463013a01b4012803b28162374447823900aa0074181829723860c542c381c1069600d4148812322125e943ab8732862b00ec04e806d004a118c7484303803a0c0c18a82971d550c56181806d004a00ec231809d04720b1418a82971d2209f40bc960c862b0c0c01d82972c990c0e11c80550076118c04e806d004a3a4419982bb058e0b1400e848105220c0c18a81bf225a458c0bc9192862b0c0cb13910702f243fa01dc06d004a08e402a803b013a007423190bf0c1a10c446d88dd11ce223c04b8291052e41ec85e862b253e1d5c24090b521aa153c9ff431384ee1bac9c443039f2e06fc7df42398606027403680250472183404b846305220a5c215907b217a236c46e862b0902239c447929f216a34bc0664303813a08e404b804100da0094231940b058e236c162890705220a5ca1a856302ba120434c81fd060508e604b8041013a01b4012801d08c642fca0588db11ce0a44a1a9109237208e424091ae813b01b409280250a5210a400e809d237246dc85c8097013a05740ff82c71f850c462ce83b2861b2cc4545837716690c2602a876106ad0c0e8af91931b86465a17fd433067e1b7a0e7c5c702c24a820e6c35d183d039e56a869705ed01ee57d8418809b256c47288490282073c0e69527009a01ea06bc2d1040902f605e80d7209900e601c80e6859700e416540bf8072) (q (ReplayFast.packedGroup 6 0x2c03040ab801a003c00e800b01465bd405590bf21063c5487b82f321b902ae00e800d014602ac8e28f8d29ee04ac3bc81ae8157003400e8341066a45aca7b812b0ef250ca051c149217e04fc8e2406580160a62030d4f700af5db40fd4053983a002c14c801d0c8e003c34e81cd00a6066c581818123b1014e0e6824f076a0fc41768b410d66014c17a8181003a002c8778f5b223246fc90680ed00a2184c03f941d0975014e60f81cd049e5e9c61b8c188093093c9698bce805316ac4b3400b8052014c02b801d0016042c0068049040a0ae415482e5050e50cc36f8329068601840d7870702465534a6f83f10d1e071431083fc8093014c208800d0052015c00e800b28661b7c0c68329068606bc024800f27ba1d9c0308707101a547c509860b1b6e2b7a030c2ff05820702024c5e70be218e431e864109461ae2014c057003a002c0068061080a50cc032802900820124a1c850f04fe0a4c17684732c564f74080842f0ece3b444728353114e0e32032c05300c2015c00e800b0216028c06385fb01560192063c00b00ae0074a19800d0ac60552055d3912502158caa3836e8147104c0378783062a019630582910146019430881f280c30a4c154805300ae0184047877525222c34a51406180ae0074005943305220aa4141805302162a34a0b807919fa491c5868bb9009217d2029c05300af0b7c102805700c209b417480c7015600c41d493a1229210543c140c78be617dc6c340ab811607b49158a5b17ce0a3a038c1131f99018603882df05220814030967700ae002c00e85cf15920a4c055407185be08141498db680c30b7c02b820500e238040304071803a002c14980570522173c5648071015714b40c98ade80e30b7c144800b003a015c56482910526081421f817504b6278c4d7833b082e17a46b887eb001a033c90d8397067a0d0428f85c50372433c27781cc80af0b7c14882052506228417884130cf21e0c4c483df00ae493c0ae40619326057202bc2df05e2081420992830f0622844c482931b6e0b7c1028679073a003400e81c105220bc420992830f0622844c481331426218c46c83e10526002c6b8833b06d2098c27781cd0ba2125c2704053803a002c6a0404f85763134023c2bb064e0cfc80b400b80161304023800f009e118c029820505220b9416f848d087613bc09280c7025a131c05d84d700ae074416b805da5a22b2a02bc9d103660aec0e08ebd1d42539a029c04f00161304023800f05220bb42468ed11b6e0eb402784c1008e003c148848d0c860bb402e898f2531013e02384c7001e0a4402782df059601dc6dc404f808e003c0058291009e4a440478053050a0494a514053809e011c00782ed1b6e014a027c291009e01fc03b82ed0342014c925929280a7002c209807700fe003414884c1008e003c6a88ed10382379c0e68df10f72146c90f404f801a011c00784c12c52002c14880bb05520a1409280c709ae2a340e080552c16539c23981dd039a35641fc87c9009a6142005c047001601fc01880772a0614bc700970080630544006400b8982011c007820505220b7c263800b002f3c045fa8475228a09f48ac82b72a65002e02384c10522081416f84c700ae06147808cf1001e58a45fa861f05520ae405d810b2a4e58d44ad800b00a6236c472923f11060184027803100e24314bf9908b218e134c00b946a80e30a84193807d161a4482018cf01001e58a45fa895b11ca220c46d923f030a58d4029800b2a4e00c43cc80c9015601c415040c9801e433c6498071864e06b4890404f8216011c0078291040a0b7c26084c719e2015c78081852c522fd4a9396350016256c46d923f111a013c02980d900620b4405d907300e21e640558d8921ce426433d946b054606d40968452815745142ab85df1bf64b4412881bd00d501c610282df008e130414884c71e02003cb148bf500ae0614b1a805319e241cc08d810b0552187ca93800b12b6236c91f8061111a0b4415c80710aae37ecb5d84d3002f162497181a1002e50bcb654071a1ce426433d82a3071e0aaa030c0bb2a12093c098801b039a307c2a9806117622c0c072820880c3474ca47914680af081416f82a909822fd467884c52eb214ec13440478982011c071807f040a0b7c143829105260a141548283008a042c02b8775003a188c5fa8cf11e0211cc0c9950925321234262845104f65d6409c94f280af038c0f88071004d011e148829300c2081414182a9050a0b7c05581fd040634d4099812f008d009e0688026808f068400e80471d16015a023c047004f032401340ab8156011424f8061040a0b7c2b1906a81570a440d08061052602aa02bc7751772582c02a82072c9e062c02b40ab8eea0aa4546802c80c30bb405585dd09d201fc09982ed082602ac0a58365052601849728291263a01dc47480e7026e16d49ff414b80ee529a055c07f02661044209807705da02ac121836304c23152055c4c503d601fc09984111aa601dc05581c90526104c2af810b02961fd492285a0829701fc099807718aa0a2c1b2850b08da131c311413384ee0032092c12305520fc40fb960482170a4400684b3143212d414993dd286612bc13f84b101da5fb424c8101142a153c287853b0ece1612080c27f27ba50e450088e51092126449582d3070a3792073c413001a) (ReplayFast.packedGroup 6 0x1b7c0d783430019009e00484110022008408b8003003a0a5c30c83310b36016c02c82ed1a060c1a010c021001a015c024800f00121044008881d000607d403187768043015c02480090822009c01080f518cd009e0078011103a23c40088013001e0024001801d060e028403b802707dd018eba387532341015e05980498022003413b80490e220bea024c0090822004400682770016012470493a0809308ecbc4924705f500f63ba8010801300740048297007a1c84008800308e202ac3ba944f003a015a01ec009052e004401f84b5007a4534b998094807b12d401f8297040a033cb9980e701290026001801d001200f402485cf08e6015e161807105924372024c0090022002c02485ed06b2027c76980e28093006c0068b0b07b20efc1eb8077160100f62608003003a051401e87208013000c00e80090982051413e803d801e186cb7a80e28013018c0088003001630ec224800f033618dc99f80e3040a002400c976d0299006617080671bf10026239800880230044102800b00ae0064adb81a121d61fbc005801100320a6413795b7034202cc1028049007a217400e81fb261e311c96085f48167002c1ac409fa4360032024c09f009200640088205000600f4bef8011040a0064001803d013e012405983f1089102ce0078011040a0064adb81a1007a08c4875801d001607ec26f86c52eda1fbc26885990bea311a01ec00b05320c2c01e409fab6e00642f64049ab6e00642f680110091024e1e5800c80930124006406783e227bc033883c811b05ac23993028033027c046801101a2024c1f683a3040a0b8400c859b2b7a0a5c001825f04621fdc1218e350c322bd48d08fa52bb60dfa049c011040a023417082e3013e006406882970006097c1f395bd18ce0e8c1ce87f70882090c006861902660f3c57a80d4811b0044015c2050016015a00cc0d100220814001800b011a006401c843c80330a5c001801d00320be40088085040a0b8408e801901a2027c14b80110006002c01587ff01660e7496a80928167007489d4093840a0b8c1ce82a5042202cc1f883cf0126003406ad1a11f0a0cfc090402b8032027c0058133073a52cc4bd8c4680330a5c008806d040a002c2148019007a5d4425e944f032e0074099924700562ee2068c011040a034404280d501da0e6c0fd82bf0b8e03cc2e1823109c61e5a076c08d040a039e0fd86c501e617bc4e28f4c81ab027c06880110046081407681fa81a3027c00882050006002c068804101aa0f8c07381fa81db0f8c00580e7aeda0e74399813281ab166c14b806d003a0354072c02508e23aaa06ac13507d1034604f859b2b7a0a5c008806d0006002ca21805f1d6a03440b4801d001a2a3401284292f26125c72340d1a886027c2cd8011003a034406a839d151a50ca06ac05f013e166cade8c67076a0044001800b06460a04a2b85f70e1654b4159811f006e09542269243070d0346a21805b013e00441028c671002017c00583710ff60bac1ce828103f5027e0088205013e033c22b95b6819f043401880e30e0e00fc00594d10a5e146c21e95bd0ff61fd498d8a16813f027c00640ab8106002204fc01d00222b24001800b013e1ca456c8a9e813f004400e82970e42000c024808308e2002600e80091f9a0b1c8e6404987960f5c584401185da0ee4024818916a21acc06d8b3f00922d440c48523165209246cc936717be213c1f08010809356dc0c48df1004600a45a88c6325a62f7a014c07713b9000e60e800302b6073400e8049001e00a4051800c8053056c0148023013e00740e690bf0cbe199c00596711542433cbba823707d253ec11d80f901a9027e007815b0052307c0e6801d001a59c4030809f086a0d048f0409f801a00740fe94fb28660d040d740619f1a071a024cc1d000600a40058299040a056c0e6801d00160034b38804903820184a7d805680c3433c8ce8053867e0ffa024c01d00160a5408680232f1202645508ac880532074bc3800d1c020bb412b815b039a0074005802900920d6405181fd00a6031cad8949f055a060c4d740539c020074006815b039a002c40e9787005201241ac80a3040207f41768257276a04ac0fa924510520abc1a995490e924bcc139879709a6027a024c00d0132319c0519503038100a6006801d1326008c0518d510381000e60e80030026307c0e6871300c201241768b41005207ea024c24f00d6014a014cc1f049e01244bc80290495018660f83dd1621014e5f185112471000e00182970eea3072001cc1d003a014c0328647001e199c03082ed103a066c17880ab039a37cc00680cf000601fc29782772ef60c6a067c2f1024e07ea001c00d049e1a5c00e80c728661224157924506860d0400186df1f125bd437c8fa30a6a4f9a055c01d015637cc00680a300fe4bdc52d8993055a03269da80c782aa50ca055c3b50b56093c60f8b4110161acc368894712aa4ff4006871d03f101860328c1d0cce003c00e800b00c2006c07181cd16065bd48ce911323c2018c17991cc80c308140328c1d0cce003c029800b001a02ac063806104ed031e1278695001a307400596f5018e5dd406482c7000a14bca2040c9801a03a406790c1210a032486f40cf801a03a4067958720f60144b1a81850fb9033e006832b1e0641e485080c980a20d2455040c7840a)))) (q (q (ReplayFast.packedGroup 6 0x251414d80c124c24dcc1ed408d8d6600741138b292802191c36785cb004d00a60118028811701ac04b924f012e18b400e808b011a101c5ef86970a0e113c03f80b315fe5004060806706050236969808b842e315c5e08be101b605bc9d7889f089e04545954037803a002c01b81af04e650e4179827e810f062c18e407b8cda264c04b8f3f041d01ae03d8b3b1692021c035809316a62d4421f8b1280d702940438b4900f62cec03583f7033a007434b80771faa03045748e0100522d440118b12810f2d2403d8b3b00d60fdc0ce83b507be0f845748b53001a03042d981470e3a078443693fc80d702340358df1151610fc0438325011601a6006800b25aa05d4034824102460256297804a811701ac59b808d1516021c1fb8b511be22ba40608249001a2cd43d78b48810f002c3ab808a80d702340358a8b0046113c2ea80030eae084a035c08d1516002c035800320022d42035cb37010e2d4c1fb819d15d20924060869700d64c92046c08d01260ad45a840938eae2d4c009977f0005023659b83c7033a1dfc0c2808d0eae000c33688372efe36dc5a68713166a5ecc4b788b3001a0c34adf408d8f322d44af1924b0425022e8008002810f203c404817080d716cc5a44067890a07ec2579727287a068430d80030eae0c2c2d3828d0c6a08ecafd406384b20b3c5ff405f800e081202dc57705b101662c98118809700740d786df068650ca024c01d026601fc063401b87c2006a010c2d71b32074200fc6b307f6202c3bf8305275d0026545800903a22b7c40782d70182091c2a98d9926ce4da45708aaf109e01dc1f0926124ee0a6c7bd40198f3e3f92004c4ef1595001e00f8019000e0074005829900da03940018019003e00e400582ed0532001c2bb8009003a1d9c3b08021009259fc02c804b024653ea02cc01d0b1e16fc0db8177029d012e001800b0aee1d5c7c2976f1771012600187670ec2513c0104039803a185200fc01900060074007801f004f06bc3b09432803f000c0038577000e00641768297003e0024001875704de1c040249727004e002c5dc92d515b1009e00e808c803f002400187570e02003c13780490265006600480030eae0064380800f003e49ac702839d0265007e00c801f0096135c004401f801e0bb414b8009003a002c0d090eb05d61fb43fa8be480330024003800b00ca075c01c85fc8013000c00c80570982000c00c800900ae00fc02c944300be0434003801d1f0a04846f682c5068a007c327802723e1016600480030032015c067803f01cd015e00e852c803f0024003803f019e039c02b800280130064003801f001230ea02bc57d03a1002600e80090bc5007e003801909820074390801d02890066001801d001e0064564876107d50066001800705da0a5c02b82e1001e038c3ab80ad1bf2097400c846501a607c40f2816302fe007c26080fb1e65015e00e8d411e0211cc2608bf48097003c00187570e0209bc09980e3009248dc0fd404985c6002c1ce87e5056500f600e90331ffa0b1c7b34021803a591c87a4009858a176a003c2ed000e024c5f1400797c6093c00187572fc60e9cbe280070042307c4678895001607ecbb6829b0ce200240e78b108013008460f824f00061d5cbf183a72f8a233c44a8007001607ecbb6829b059a002405d803d101e234c4a586d50d5a0074268804923a648043e08d8a809300740108c1f049e000c3ab97e3074e5f1446a88cf112a001c00581fb2eda0a6c16680090176134401e88d312961b4c326880f0daa189c357826710aa59bc09882d1083a532447e8389106621d437b804926fa4472024ce2f0206479a01ec24f00061d5cbf183a72f8a234c4a580070eba1b4a010c007049e000c3ab97e307a61024469894b119e25540ab86d2800f000c3ab97e3001607340fd976d0536001c2e3934f074e07340b0824f02622f8c60c8bcf017257f2003cb1100061d5cbf183a7004201ac001824f101e1d5c5f189f913ea35bc1778c0d205e195405e88d504360364003886b0af603dc0ec4021839a02d405d85c70736004600187572b6d00262e380b48007008410280090022002c0018aa300960f9c01e865f0cce07ecbb686c5054e132201ec003002200740108009154602dc0098609102a1894102800b05323ee428a8745017d00ae00e917f1f6a0b1c8504027a1e608548384003801600ac14c803d289e0024005802100560a642cd8027007a319c06f800d003a02640e0801100260fc410282e100de000c02b81fb09be4d340e281092d261f6417b403d807a00ae013800f0022199c001804908e6003401582772dea561c43997cc80930a5c007800d01d200ae0108009002253ec0ad94f6804f00ac010c027004201fc008881d00060074024827f00b2016c460955308e6120ca1c405b8006008403f80270092016400e827f002220743b897ed27ba5d1c6374059803a003c17c4049804e008403f80090822004440e800300160124007800d03ea01bc3bb829900ae1d1c28a4057803a46847c28fa5064e0b1c0db846b230501260088775052e008400480111c1220743b98743011601bc04d88c1004e104400182ed114233aca8c80870019009e010814300210086004841100222074010802702660e7405884691c123152013c02701650086013802100160d64260801d2866) (q (ReplayFast.packedGroup 6 0x164c02a834b040d008e019804105220a541998199010a008c1108205076e07ea011c02300660ccc0cc8297052a00740cb82ed007e000c30a89e3009900fe14b801d000614341639400804700cc148829500de5e241998297011e1dd4586802302520fbc5518041010a0bb4075831116f255ea019c00d00da00cc00e800d0086014401f8297003a00340258a8301de017c12d8413101a22e40e0800705fe125c19292832ca633e40e68b612cc5014600e800d0b26028c02a834b058e3f2a025c01d007e0034ade804b00be0bb417f804d8822104c0fa82b1055a2284b8c8d70809756f4633800d0b260c4c0254043804e01542c3834528f900fe3ab80028067010ca278592804f0ce4029401996b2583200bc01900160a640e5802700ba006400d80170182003c336801d08c6019c019803f034204cc1da852f098a11fc74593ff00ae4ecc03b82ed08260c8c11289a280930bb400f403f80fe394a019c1a50016038c6fc823d1e0233c45fa8051141d009e02e80c10032006c00b801d0492072c01382ed00d6007c9b3884f24c2143c14d937324ee079a013c00b003a0d641f8804880330174036801708c60304005801d0492018c013848100664ef434b855300323e72019c0c1004e005c245848700c601b407f884f11fe013400d800b003a092461a80dd2626123c26882ed012e01ac16d829b1a824bdc019402780c60134036801b00ee00fc038802717c101c606080ff10aa253c005824903964ef4709806b0d5a10f2031c06d018203fc4288865009a006c00b818707ba0bb4040801e809b005c0368097007600bcbbf87130036072c1ea80c101fe2144429885512aa234c4a7804d29565aa40c3404d98025a8c0cf402f8036002c0318a8d25fa552455a401b802e0304005801d0492072c00d802f040a00e41da804d00da024414b977f013a04ec12280ff0436214c07e88d30b56375421e850d05de2ffa02ec4ef002d013601c802f003603040e5804d00ca017400694f7000901760338036809b006c00e804d098a3752026c1cb007200bc102801b002e0304005843d009a10dc26283b51d16015e17b84ef1bba2fc201cc01b002e030400e81cb04f600e42628048809b002c2fe895c80930fac0058f790b9e0a64564806705e601c201cc09702ba038a017c01b002e030400e81cb103237cc01780390f9e038c03f8d4105da527a01cc01d1be604140068411103201fc020800503ea4ed40348c22805f006c00e8df3002e030412481cb005e0ed4006977f05da01ac004818502824d9c428886503b207842d592cd1baa54ac0ae830917b900be00d801d1032005c00587cf0f0e1e142db82988037004c007801700160a6401d801b012e348a00dc0170016003c14c802f003a006c3e48e4d00724a842544039801a002c00782990396025c17680090282057436f402f80361ee409187c9076a004c00780170016072c297851b053201b401f847b071600ec0f48311005e0bb4004800d02820e145ee8244805f1ee401f851b02460e2c18883e68037003c00b801b0043025c032401b83960084007800b003a1314964801b0532002c01f838b087a059c03f82048037007401081cb002e1314964800b005e00fc21e801a805f07440108017001e13bc0608249041610ec02e4021801e005c060801d004200bc1eb800c805f06140058f790e42118c7c0801b05a2025c2e7802f0471008600e80170182003c672800b1ef21c8423181cb0042081412f82d100723e040248271009a173c37e8141047101366a0820505c202ac4f6807d1591012610282d10e42015c9c7403980260f44ada4027804e00a6176806a804f030412480db26ce03c44274021801e002c14c824905da01b400e8d410536004c03582db0459005e060801d0492072c003805f000601ac3ab802126ce213c9308027005210fc00b8d41053649dc11181d0802f017c21f800f000e01ac1fd81cb018636e403f851b05ba0c3c26284c10e4a3c0400b97592c522fd4026800c8053003c001875700be002c14c802900fe146c2cd80c50ab500a602f80070822000c0fd81270071009e06080210396017c00e8df31032000c003804908220034014800503ea009a014cdf31b721314014404984f61f3ca4f84c51a8100a640c87cd0f0a00340248919012a0c82010c00304b2001c03580c104924d9c0108855129e5a0403a4021800e01ac12781cd26d1006e1028009803a007c004807b087e594c192800d012e493c283807f01660322004c01f00d607440148a850042002400d8aae80530b5c00e81530b8e0034726823e803f00a4046806b0016074435982d701b60fec5708adf10161a5c0669549154e1cfc00f8aaf00ee022c9b885c315a22b6c38b877d015e1ea2046c06b0052074435982d701b6207433687770e762b844058697003e2abcbc3808ba58e2a12014c07b0052113c0f1809704b600a40d181650a0e02cc03f813b00160074231806b0386061c0c781950312036c06083dd0a1a019c01384992a9e13442d5847f08b603f47cd81a90356209a014c097003a01ac045807700520234595821718c60304283813b0166143403380270536553c93b84d1113e16ac435885503b50236014807700d61acc04b86970166023404983b9088a2cfa049c69700d61acc00e94010c8e019c36780270606) (ReplayFast.packedGroup 5 0xfe00090b0807b000485f40378002422201ac001213900ce00090828063000483d402f80024302015c0011e29009e00090f6803f0004867401980ca081404b82910122006401d808f07d25ccc4c880a70b21006603280910522025c01d806d151a116400c802f027a04d40ea815e8033019404b803b08b22a34148820500da0274017813d026a0fa40ea88a913220a943fd87f5075a567a00acb33002e4e149bb4013810e0152002d18d00d50006006801f00320074009807f00020012009c00d0026007c013921b001e0052013c00d003e006400e8001004e00160598004804f004c00084d724d601e200cc01304ee003c00c401f8002191c0324005802600141638060802b09f419c832d22d1004e00f8707002a4d24009937c803f003400a82bd00b10056006801d004e003c00a801f01c601142b1401f87d60d045644015803e158c00a802b073a612c159402b804e007c2b0800f000200da013c00100c900963368002803f0004059801e80470bb4004401f80a200740068179006500060118097001a008c036831d003e009c19c80830682007414882972c5205f400090ed00fe0d3c10282d100561ccc006802300da0c7400f80270002043c1488339064e007401291208057118c6ec911500e6473a000c02300da0c74006801f004e0ce414b8291064e0d040188001019600aa018c01d00da3f5c163803480570b1c7d94025852e1dd4b99808900821d6c67e87071c021f94102401f8046121c0118097004a02a4020801f001a008c036831d064e0074148829700620bb40358009070a0ddc0658f8d04e200ac0db8191007a111c10c801715f24ef46f88bc4807b0104aa4816924da327c29581ef220500c60068a9f0ac628240b4402580460a44036831d001a164c007801f067e0c9c2318271075a0064814900f0ece1dba00fc023012e008c3368775004a02a40209733011e01bc006806d063a0c9c00e8291011200c440e8837082236dc17681071d4601ac00f823b06ee05741ef81ef135e2e7414e912480630224020820507e20fa44c888a919fa038442f40258046025c011866d0eea5ccc047800d00da0c741a08339003a0a440488025006201dc6db82ed09d6354402381c0806302ec00682050bfa029c2a282d5046a03fc428885310aa2554469894f260e5aac3524025804619b4047800d00da0c7419f8327003a0bfc01e94fb073a207420885828047008c0868291003a00340368297007e009c01880e300aa00942c38707068a09f488381bf23260444ba881fb09ce20945e1902b0a5d00fe011810d003a00342cd81d7015a00fc02f880d009e070201fc00d0067))) (q (q (ReplayFast.packedGroup 4 0x4014800f0d2e1e6400d824d003a00f40c993bc801f000400b800f002200860c38df103c50046000800f002e000c00880211be2594c58880170006001cb408945118e2bfa010cc1f0ae22cac2198c56802300040078003000e00846f88c1f10ae2b82007c01700061d5c008800504d610cc0f14005801a000c38c8697003a009c01e800f0009008600b80030eae0a7a00fc185003701240004019a9022b8200ac757004900163b38044800300740068001030a035c0028067001e0a5c14985ed034a0684875805f0cd219b4028801502ea5674120804b01f1001602f80210003035c006800500ce003c14b8293003a017c3368019000205aa00cc01d08b20b9c0158697006604d400d813c800b003400e800500be0064005829900761164173801f006604d401c813c80670e0c6024005801a007406b8775011e5ccc037805f003200cc002823500a6007e34b83d9003d001601d803f000a165c585403381ae0aa4bba978906b21c1c027809108590006023802f0062523446d889128c611fc000402b806600ac02082f3004d014e029838121e1014e55e837515590146231831d008e5f9c0184007800e01aa004c2d10011013e3f2806a809b0b44192404b854e01aa000c0012169011e00090b2808b0004879404380023dfa020c00121b9) (ReplayFast.packedGroup 3 0x240028216802300040018757000e0024006838506f20b5c21f9653009a01a417e400f870a0052004c011002e00240108000801300040048011001e003400a8185070a00646f8802c80331d5c00c401d830a0056011800080130004007800d0052002400a8377002601fc00dc0010076118c00e800b007a00c400d82990d261a54132827900ce2b24a1980432606104420981f5045e1bec01a40158002005c008801518c637c459440158002004400a8db7011e2f0200dc03b06b200ba008c799001e007c008800f0016006c14c80150459006e0e8800b001a0a5c01d8377003608acaa4821c803700046db81d28023)) (q (ReplayFast.packedGroup 2 0x1c00d82fc8017000c007800c800b000c0048005007602ccbbf83b8800b000c00e8009001a0b5c1bb8004800f0004004800b2a920c5422e4005800200241dc831505f9000e00481c30002000c3ab8007001200146f88011002e0b5c1109653009a0064200829d006d0066004805b0005005e2be83a6800b) (ReplayFast.packedGroup 0 0x200240e140018002000c002800b002a004c03f80290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39700 : (runProg 6 (evenMask 217) (s39700,get4 s39700 0) p39700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3260 127),(R Z7042 u82 82),(R u1 Z3 1)⟩,⟨Z716,(R Z4649 u106 106),Z7817,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5749 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6436,Z2541,Z2541⟩⟩,⟨⟨Z172,Z3495,(R Z7185 u82 82),Z172⟩,⟨(R Z941 u20 20),Z4911,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1851 104),Z5968,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2732 113),Z6572,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3684,Z7321,(R (R Z377 u24 24) u40 40)⟩,⟨Z1235,Z5137,Z1235,Z1235⟩,⟨Z2083,Z6099,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6749 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,Z7596,(R u79 Z557 79)⟩,⟨Z1406,(R Z5550 u90 90),Z1406,Z1406⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z6220 u82 82),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨(R u63 Z3137 63),(R Z6906 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3316 u112 112),Z7080,(R u65 Z28 65)⟩,⟨(R u15 Z737 15),(R (R Z4710 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5788,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6479 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3543,(R Z7217 u82 82),(R u1 Z206 1)⟩,⟨Z1038,Z4981,Z1038,Z1038⟩,⟨(R u102 Z1900 102),Z6016,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),Z6620,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z423 1),Z3746,Z7412,(R u1 Z423 1)⟩,⟨(R Z1286 u90 90),(R Z5177 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2133 u106 106),Z6127,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2987,Z6790,Z2987,Z2987⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4070,(R Z7643 u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨Z1480,Z5598,Z1480,Z1480⟩,⟨Z2342,Z6252,Z2342,Z2342⟩,⟨Z3194,Z6935,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R Z7114 u92 92),(R u65 Z63 65)⟩,⟨(R u79 Z755 79),Z4803,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R Z5845 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6504,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3591,(R (R Z7237 u82 82) u92 92),(R u22 Z261 22)⟩,⟨(R u22 Z1086 22),Z5015,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6043,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2849 127),Z6694,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,Z3817,Z7438,Z471⟩,⟨Z1303,(R (R Z5469 u48 48) u112 112),Z1303,Z1303⟩,⟨(R u44 Z2150 44),Z6156,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3037 63),Z6835,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4374 u90 90),(R Z7684 u92 92),(R u79 Z657 79)⟩,⟨Z1506,(R (R Z5649 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u102 Z2382 102),Z6290,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3216,(R Z6974 u92 92),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z7142,(R u65 Z126 65)⟩,⟨Z811,(R Z4861 u106 106),Z811,Z811⟩,⟨Z1817,(R (R Z5870 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u84 Z2683 84),Z6539,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3637,(R Z7262 u82 82),(R u15 Z317 15)⟩,⟨(R u88 Z1158 88),(R (R Z5053 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2006 104),Z6070,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6720,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3861,(R Z7568 u92 92),(R (R Z510 u90 90) u106 106)⟩,⟨Z1366,(R Z5518 u90 90),Z1366,Z1366⟩,⟨(R Z2236 u108 108),(R Z6190 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3087 44),Z6883,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z696,Z4506,Z7732,Z696⟩,⟨Z1530,(R (R Z5704 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2515 49),Z6338,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),Z7000,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3265 63),(R Z7050 u82 82),(R u1 Z7 1)⟩,⟨Z720,(R (R (R Z4658 u48 48) u106 106) u112 112),Z7849,Z720⟩,⟨(R Z1628 u24 24),(R (R Z5764 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3505,(R (R Z7190 u82 82) u92 92),(R u84 Z177 84)⟩,⟨(R u84 Z951 84),Z4920,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1860,(R Z5983 u92 92),Z1860,Z1860⟩,⟨(R u113 Z2743 113),Z6587,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3701,(R Z7341 u92 92),(R u104 Z386 104)⟩,⟨Z1247,Z5146,Z1247,Z1247⟩,⟨Z2095,(R Z6104 u82 82),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R Z6754 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z579,Z3978,Z7629,Z579⟩,⟨(R Z1415 u20 20),(R (R Z5567 u90 90) u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2295,(R Z6225 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6911 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z7097,Z35⟩,⟨(R u79 Z742 79),(R (R Z4718 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R Z5822 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6486 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3561,(R Z7223 u82 82),(R u65 Z221 65)⟩,⟨Z1065,Z4988,Z1065,Z1065⟩,⟨(R u102 Z1907 102),Z6022,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2796 102),Z6627,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3767,(R Z7423 u92 92),(R u65 Z437 65)⟩,⟨Z1291,(R (R Z5188 u48 48) u112 112),Z1291,Z1291⟩,⟨(R u44 Z2138 44),Z6132,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2991,Z6808,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4108 u48 48) u112 112),(R Z7650 u92 92),(R u15 Z619 15)⟩,⟨Z1491,Z5605,Z1491,Z1491⟩,⟨Z2347,Z6258,Z2347,Z2347⟩,⟨Z3198,Z6942,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,Z7118,(R u65 Z70 65)⟩,⟨(R u15 Z760 15),(R Z4816 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1789,Z1789⟩,⟨Z2652,Z6518,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z282 102),Z3596,(R Z7242 u82 82),(R u102 Z282 102)⟩,⟨(R u22 Z1096 22),Z5020,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z1967 102),(R Z6053 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2859,Z6700,Z2859,Z2859⟩⟩,⟨⟨Z480,Z3828,Z7444,Z480⟩,⟨Z1307,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1307,Z1307⟩,⟨Z2154,Z6163,Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z6839,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,Z4422,Z7691,Z669⟩,⟨Z1510,(R Z5656 u106 106),Z1510,Z1510⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6304 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3222,(R Z6980 u92 92),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,Z7161,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,Z5922,Z1822,Z1822⟩,⟨(R u84 Z2689 84),Z6548,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3644,(R Z7279 u82 82),(R u79 Z331 79)⟩,⟨Z1167,(R (R Z5098 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u104 Z2013 104),Z6079,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2899 104),Z6725,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3873,(R Z7575 u92 92),(R u15 Z519 15)⟩,⟨Z1387,(R (R Z5525 u90 90) u106 106),Z1387,Z1387⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨Z3093,(R Z6889 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z704,Z4534,Z7755,Z704⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5725 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z6347,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z7023,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3271 63),(R Z7056 u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),(R Z4665 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1646 88),(R Z5772 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2549 49),(R Z6455 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3521,(R Z7194 u82 82),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4969 u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1885,Z5992,Z1885,Z1885⟩,⟨Z2753,Z6592,Z2753,Z2753⟩⟩,⟨⟨(R u104 Z392 104),Z3726,Z7347,(R u104 Z392 104)⟩,⟨Z1260,(R (R Z5153 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2105,Z6112,Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z6760 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u44 Z584 44),Z4010,(R Z7633 u92 92),(R u44 Z584 44)⟩,⟨Z1452,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1452,Z1452⟩,⟨Z2304,(R Z6230 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6916 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,Z7104,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),(R Z4737 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1736,(R (R Z5832 u48 48) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2610 49),(R Z6491 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3574,(R (R Z7227 u82 82) u92 92),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),Z5002,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6031,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2814 63),Z6660,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R Z7428 u92 92),(R u65 Z447 65)⟩,⟨Z1295,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1295,Z1295⟩,⟨Z2142,Z6138,Z2142,Z2142⟩,⟨(R Z3013 u90 90),(R Z6819 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z631 15),Z4142,(R Z7659 u92 92),(R u15 Z631 15)⟩,⟨Z1497,Z5615,Z1497,Z1497⟩,⟨Z2358,Z6270,Z2358,Z2358⟩,⟨Z3202,(R Z6959 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,Z7126,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),(R Z4831 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1799,(R (R Z5853 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2668,Z6526,Z2668,Z2668⟩⟩,⟨⟨(R u102 Z291 102),Z3616,(R Z7247 u82 82),(R u102 Z291 102)⟩,⟨Z1129,(R (R (R Z5038 u48 48) u106 106) u112 112),Z1129,Z1129⟩,⟨(R u102 Z1975 102),Z6058,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2881 u24 24),Z6706,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z484,Z3832,Z7458,Z484⟩,⟨Z1314,(R (R Z5504 u48 48) u112 112),Z1314,Z1314⟩,⟨(R u44 Z2191 44),(R Z6170 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),Z6847,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4458,Z7702,Z688⟩,⟨(R u22 Z1514 22),Z5671,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,Z6988,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z152,Z3462,Z7170,Z152⟩,⟨(R u22 Z881 22),(R (R Z4890 u48 48) u112 112),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u44 Z1832 44),Z5955,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2700,Z6559,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3651,(R Z7289 u82 82),(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6088,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2903 88),Z6730,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3877,Z7579,(R u79 Z539 79)⟩,⟨(R Z1392 u92 92),(R (R Z5535 u90 90) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u44 Z2250 44),(R Z6202 u82 82),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3119 u92 92),Z6897,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z708,(R Z4562 u106 106),Z7766,Z708⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5734 u48 48) u106 106) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z6408,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z7032,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3294 127),(R Z7070 u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z731 15),(R (R Z4694 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5779 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6463 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z189,Z3536,(R Z7200 u82 82),Z189⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4976 u90 90),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z1894 u38 38),Z5999,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u22 Z2771 22),Z6608,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3737,Z7393,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1280,(R Z5173 u106 106),Z1280,Z1280⟩,⟨Z2125,(R Z6122 u92 92),Z2125,Z2125⟩,⟨Z2978,(R Z6781 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z602,(R (R Z4034 u48 48) u112 112),(R Z7639 u92 92),Z602⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨Z2327,Z6242,Z2327,Z2327⟩,⟨Z3177,Z6921,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R Z7108 u92 92),(R u1 Z43 1)⟩,⟨(R u79 Z750 79),(R (R Z4747 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2624 113),Z6496,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z244,Z3581,(R (R Z7232 u82 82) u92 92),Z244⟩,⟨(R u22 Z1082 22),Z5009,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u102 Z1957 102),(R Z6036 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),Z6667,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3799,(R Z7433 u92 92),Z455⟩,⟨Z1299,(R Z5457 u106 106),Z1299,Z1299⟩,⟨Z2146,Z6147,Z2146,Z2146⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6828 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4174 u48 48) u112 112),(R Z7676 u92 92),(R u79 Z646 79)⟩,⟨(R u22 Z1502 22),(R Z5636 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2371 u48 48),Z6282,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3210,Z6970,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,Z7133,(R u65 Z115 65)⟩,⟨(R u79 Z789 79),(R (R Z4845 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1812,(R (R Z5863 u48 48) u112 112),Z1812,Z1812⟩,⟨(R Z2673 u20 20),Z6532,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z305 15),Z3620,(R Z7253 u82 82),(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),Z5045,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2001 u40 40),Z6064,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6713,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z506 u90 90),Z3849,Z7486,(R Z506 u90 90)⟩,⟨Z1356,(R Z5510 u90 90),Z1356,Z1356⟩,⟨Z2229,(R Z6182 u82 82),Z2229,Z2229⟩,⟨(R u44 Z3079 44),Z6873,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z692,Z4482,Z7728,Z692⟩,⟨(R u22 Z1518 22),(R Z5691 u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2509 49),Z6320,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),Z6992,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3488,(R Z7175 u82 82),(R Z164 u20 20)⟩,⟨Z935,(R (R Z4900 u48 48) u112 112),Z935,Z935⟩,⟨(R u104 Z1845 104),(R Z5962 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2718 49),Z6566,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z364,Z3666,(R Z7295 u92 92),Z364⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5125,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2066 104),Z6094,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2920 49),Z6737,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3881,Z7586,(R u79 Z550 79)⟩,⟨Z1398,(R Z5541 u90 90),Z1398,Z1398⟩,⟨(R u44 Z2257 44),(R Z6211 u82 82),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6901 u82 82),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z712,(R (R Z4575 u48 48) u112 112),Z7793,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5741,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6416,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z7036,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3261 127),(R Z7043 u82 82),(R u1 Z4 1)⟩,⟨Z717,(R Z4650 u106 106),Z7838,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5750,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z6438,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3496,(R Z7186 u82 82),(R u84 Z173 84)⟩,⟨(R u84 Z948 84),(R Z4914 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u113 Z2733 113),Z6579,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3686,Z7330,(R (R Z378 u24 24) u40 40)⟩,⟨Z1236,Z5138,Z1236,Z1236⟩,⟨Z2084,Z6100,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z6751 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z562,Z3903,Z7603,Z562⟩,⟨Z1407,(R (R Z5559 u90 90) u106 106),Z1407,Z1407⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z6222 u82 82),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6907 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z7081,(R u65 Z29 65)⟩,⟨(R u15 Z738 15),(R (R Z4711 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),(R Z6480 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z207 1),Z3553,(R Z7218 u82 82),(R u1 Z207 1)⟩,⟨Z1049,Z4983,Z1049,Z1049⟩,⟨(R u102 Z1901 102),Z6018,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,Z6622,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z424 1),Z3756,Z7420,(R u1 Z424 1)⟩,⟨Z1287,(R (R Z5179 u48 48) u112 112),Z1287,Z1287⟩,⟨(R Z2134 u106 106),Z6128,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2988,Z6791,Z2988,Z2988⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4074,(R Z7646 u92 92),(R (R Z616 u92 92) u108 108)⟩,⟨Z1481,Z5600,Z1481,Z1481⟩,⟨Z2343,Z6254,Z2343,Z2343⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R Z7115 u92 92),(R u65 Z65 65)⟩,⟨(R u79 Z757 79),(R (R Z4809 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,(R Z5846 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z6510,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3593,(R Z7238 u82 82),(R Z269 u38 38)⟩,⟨(R u22 Z1093 22),(R (R Z5017 u48 48) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6044,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2850 127),Z6695,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z3823,Z7440,Z472⟩,⟨Z1304,Z5471,Z1304,Z1304⟩,⟨(R u44 Z2151 44),Z6159,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3045 127),Z6836,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4378 u90 90),(R Z7685 u92 92),(R u79 Z658 79)⟩,⟨Z1507,Z5650,Z1507,Z1507⟩,⟨(R u102 Z2383 102),Z6292,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3218,(R Z6976 u92 92),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,Z7143,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4864 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R (R Z5871 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2684,Z6540,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z318 15),Z3639,(R Z7263 u82 82),(R u15 Z318 15)⟩,⟨(R u88 Z1159 88),Z5054,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2007 104),Z6071,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6721,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3864,(R Z7569 u92 92),(R (R Z511 u90 90) u106 106)⟩,⟨Z1381,(R Z5519 u90 90),Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z6192 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3088 44),(R Z6884 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z697,Z4510,Z7738,Z697⟩,⟨Z1536,(R (R Z5713 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6340,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z7006,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3266 63),(R Z7051 u82 82),(R u1 Z8 1)⟩,⟨Z721,(R (R (R Z4659 u48 48) u106 106) u112 112),Z7850,Z721⟩,⟨Z1629,(R Z5768 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3506,(R Z7191 u82 82),(R u84 Z179 84)⟩,⟨(R u84 Z952 84),(R (R Z4962 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1863 104),(R Z5984 u92 92),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2744 113),Z6588,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3703,(R Z7342 u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1248,Z5147,Z1248,Z1248⟩,⟨Z2096,Z6106,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6755 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z580 44),Z3998,Z7630,(R u44 Z580 44)⟩,⟨(R Z1418 u20 20),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2300,(R Z6226 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6913 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,Z7098,(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4722,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1733 u38 38),Z5823,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2598 49),(R Z6487 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3563,(R Z7224 u82 82),(R u65 Z225 65)⟩,⟨Z1069,Z4989,Z1069,Z1069⟩,⟨Z1911,Z6023,Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6628,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R Z7424 u92 92),(R u65 Z440 65)⟩,⟨Z1292,(R (R Z5189 u48 48) u112 112),Z1292,Z1292⟩,⟨(R u44 Z2139 44),Z6134,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2992,Z6809,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z620 15),Z4118,(R Z7651 u92 92),(R u15 Z620 15)⟩,⟨Z1494,Z5606,Z1494,Z1494⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨Z3199,Z6943,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z7119,Z88⟩,⟨(R u15 Z761 15),(R (R Z4819 u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5850 u106 106),Z1791,Z1791⟩,⟨Z2653,Z6519,Z2653,Z2653⟩⟩,⟨⟨Z284,Z3613,(R Z7244 u82 82),Z284⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5032 u48 48) u112 112),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R u102 Z1968 102),(R Z6054 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2860,Z6702,Z2860,Z2860⟩⟩,⟨⟨Z481,Z3829,Z7450,Z481⟩,⟨Z1308,(R Z5492 u106 106),Z1308,Z1308⟩,⟨Z2155,Z6164,Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z6842,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z4426,Z7694,Z671⟩,⟨(R u22 Z1511 22),(R (R Z5659 u48 48) u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3223,(R Z6981 u92 92),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z139,Z3456,Z7162,Z139⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1826 44),Z5938,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2691 84),Z6554,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3645,(R Z7281 u82 82),(R u79 Z340 79)⟩,⟨Z1181,(R Z5103 u90 90),Z1181,Z1181⟩,⟨Z2015,Z6080,Z2015,Z2015⟩,⟨(R u88 Z2900 88),Z6727,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z525 15),Z3874,(R Z7576 u92 92),(R u15 Z525 15)⟩,⟨(R Z1388 u92 92),(R (R (R Z5528 u48 48) u90 90) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u44 Z2244 44),(R Z6198 u82 82),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3099,Z6890,Z3099,Z3099⟩⟩,⟨⟨Z705,(R (R Z4538 u48 48) u112 112),Z7757,Z705⟩,⟨(R Z1549 u90 90),(R (R Z5728 u48 48) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6402 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z7024,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3273 63),Z7057,(R u65 Z19 65)⟩,⟨(R u15 Z727 15),(R Z4670 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1647 88),(R Z5773 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2550 49),(R Z6456 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3524,(R Z7196 u82 82),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4972 u90 90) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1886,Z5994,Z1886,Z1886⟩,⟨(R u22 Z2757 22),Z6595,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u88 Z393 88),Z3729,Z7351,(R u88 Z393 88)⟩,⟨Z1273,Z5156,Z1273,Z1273⟩,⟨Z2107,Z6118,Z2107,Z2107⟩,⟨Z2965,(R Z6761 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u44 Z585 44),(R Z4022 u106 106),(R Z7634 u92 92),(R u44 Z585 44)⟩,⟨Z1464,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1464,Z1464⟩,⟨Z2312,(R Z6231 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z6917,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,Z7105,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4738,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R (R Z5833 u48 48) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),(R Z6492 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,(R (R Z7228 u82 82) u92 92),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z5004,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6032,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2815 63),Z6663,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R Z7430 u92 92),(R u65 Z449 65)⟩,⟨Z1296,(R Z5436 u106 106),Z1296,Z1296⟩,⟨Z2143,Z6139,Z2143,Z2143⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6820 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z632 15),Z4146,(R Z7664 u92 92),(R u15 Z632 15)⟩,⟨Z1499,(R (R Z5628 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2367,Z6272,Z2367,Z2367⟩,⟨Z3203,Z6960,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,Z7127,(R u1 Z92 1)⟩,⟨(R u79 Z785 79),(R (R Z4834 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1800,(R (R Z5857 u48 48) u112 112),Z1800,Z1800⟩,⟨(R Z2669 u20 20),Z6528,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3617,(R Z7248 u82 82),(R Z294 u86 86)⟩,⟨Z1141,(R Z5040 u106 106),Z1141,Z1141⟩,⟨Z1977,Z6059,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6708,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z485,Z3842,Z7459,Z485⟩,⟨Z1341,(R (R Z5505 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u44 Z2192 44),(R Z6172 u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3063 127),Z6853,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4462,Z7710,Z689⟩,⟨(R u22 Z1515 22),(R (R Z5683 u48 48) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6315,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,Z6989,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z154,Z3464,Z7171,Z154⟩,⟨(R Z888 u20 20),(R (R Z4894 u48 48) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u44 Z1833 44),Z5956,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2706 49),Z6560,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3661,(R Z7290 u82 82),(R u79 Z346 79)⟩,⟨(R u88 Z1216 88),(R Z5112 u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6090,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6731 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3878,Z7582,(R u79 Z543 79)⟩,⟨Z1393,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1393,Z1393⟩,⟨(R u44 Z2251 44),(R Z6203 u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6898,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z709,Z4568,Z7767,Z709⟩,⟨Z1553,(R Z5736 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z7033,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),Z7071,(R u65 Z24 65)⟩,⟨(R u15 Z732 15),Z4702,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5783 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6464 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3538,(R Z7201 u82 82),Z194⟩,⟨Z1023,(R Z4977 u90 90),Z1023,Z1023⟩,⟨(R Z1896 u38 38),Z6000,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z6615,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z406,Z3741,Z7395,Z406⟩,⟨(R Z1282 u90 90),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2128,(R Z6123 u92 92),Z2128,Z2128⟩,⟨Z2981,Z6782,Z2981,Z2981⟩⟩,⟨⟨(R Z612 u92 92),Z4038,(R Z7640 u92 92),(R Z612 u92 92)⟩,⟨Z1471,(R Z5591 u106 106),Z1471,Z1471⟩,⟨Z2328,Z6244,Z2328,Z2328⟩,⟨Z3182,Z6923,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R Z7109 u92 92),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4749,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5841 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6499,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3585,(R (R Z7234 u82 82) u92 92),Z247⟩,⟨(R u22 Z1083 22),Z5010,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u102 Z1960 102),Z6039,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),Z6668,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3810,Z7434,Z459⟩,⟨Z1300,(R (R Z5460 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u44 Z2147 44),Z6148,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),Z4178,(R Z7677 u92 92),(R u79 Z647 79)⟩,⟨Z1503,(R (R Z5643 u48 48) u112 112),Z1503,Z1503⟩,⟨(R (R Z2372 u38 38) u48 48),Z6283,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3212,(R Z6971 u92 92),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,Z7134,(R u65 Z116 65)⟩,⟨(R u79 Z790 79),(R Z4852 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1813,(R (R Z5864 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2678,Z6534,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z308 15),Z3632,(R Z7254 u82 82),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R (R Z5047 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2002 u40 40),Z6066,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2886,(R Z6714 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R Z507 u106 106),Z3854,Z7487,(R Z507 u106 106)⟩,⟨Z1361,(R Z5511 u90 90),Z1361,Z1361⟩,⟨Z2230,(R Z6184 u82 82),Z2230,Z2230⟩,⟨Z3084,Z6879,Z3084,Z3084⟩⟩,⟨⟨Z693,(R Z4486 u106 106),Z7729,Z693⟩,⟨Z1519,(R (R Z5694 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2510 49),Z6328,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z6995,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3489,(R (R Z7176 u82 82) u92 92),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),(R Z4907 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1847,(R Z5963 u82 82),Z1847,Z1847⟩,⟨(R u49 Z2719 49),Z6567,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3668,Z7296,(R Z374 u24 24)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5127,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6095,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2921 49),Z6738,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3882,Z7587,(R u79 Z551 79)⟩,⟨Z1400,(R (R Z5544 u90 90) u106 106),Z1400,Z1400⟩,⟨(R u44 Z2258 44),(R Z6212 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3124,(R Z6902 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z713,(R (R Z4576 u48 48) u112 112),Z7794,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5743 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),(R Z7038 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3262 127),(R Z7047 u82 82),(R u1 Z5 1)⟩,⟨Z718,(R Z4652 u106 106),Z7839,Z718⟩,⟨Z1606,Z5752,Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6440,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3498,(R Z7187 u82 82),(R u84 Z175 84)⟩,⟨(R u84 Z949 84),(R (R Z4917 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z1856 104),Z5978,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2738 113),Z6580,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3688,Z7331,(R (R Z379 u24 24) u40 40)⟩,⟨Z1239,(R Z5141 u106 106),Z1239,Z1239⟩,⟨Z2087,(R Z6102 u82 82),Z2087,Z2087⟩,⟨(R u113 Z2946 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z565,(R (R Z3959 u48 48) u112 112),Z7604,Z565⟩,⟨Z1410,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1410,Z1410⟩,⟨(R u44 Z2266 44),(R Z6223 u82 82),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u127 Z3151 127),(R Z6908 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R Z7095 u92 92),(R u65 Z31 65)⟩,⟨(R u15 Z739 15),(R (R Z4714 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6482 u92 92),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z212 1),Z3555,(R Z7219 u82 82),(R u1 Z212 1)⟩,⟨Z1063,(R Z4984 u106 106),Z1063,Z1063⟩,⟨(R u102 Z1905 102),Z6019,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),Z6623,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3763,Z7421,(R u1 Z426 1)⟩,⟨Z1289,(R (R Z5183 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨Z2989,(R Z6806 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4078,(R Z7648 u92 92),(R (R Z617 u92 92) u108 108)⟩,⟨Z1482,(R Z5601 u106 106),Z1482,Z1482⟩,⟨Z2344,Z6255,Z2344,Z2344⟩,⟨Z3196,Z6937,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R Z7116 u92 92),(R u65 Z66 65)⟩,⟨Z758,(R Z4813 u90 90),Z758,Z758⟩,⟨Z1787,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1787,Z1787⟩,⟨Z2645,Z6511,Z2645,Z2645⟩⟩,⟨⟨Z275,Z3594,(R Z7239 u82 82),Z275⟩,⟨(R u22 Z1094 22),Z5018,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6050,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2852 127),Z6696,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z475,Z3826,Z7441,Z475⟩,⟨Z1305,(R (R Z5484 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u44 Z2152 44),Z6160,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3049 127),Z6837,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4406 u48 48) u90 90) u112 112),(R Z7687 u92 92),(R u79 Z659 79)⟩,⟨(R u22 Z1508 22),Z5652,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2384,Z6298,Z2384,Z2384⟩,⟨Z3220,(R Z6978 u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,Z7149,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4866,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z1820 44),Z5872,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2687,Z6546,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z320 15),Z3641,(R Z7269 u82 82),(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),Z5056,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2009 104),Z6072,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6722,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z512,Z3866,(R Z7572 u92 92),Z512⟩,⟨Z1382,(R Z5521 u90 90),Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z6194 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3090 44),Z6886,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨Z702,Z4514,Z7739,Z702⟩,⟨Z1542,Z5715,Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6342,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),Z7007,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3268 63),(R Z7052 u82 82),(R u1 Z9 1)⟩,⟨Z722,(R (R (R Z4660 u48 48) u106 106) u112 112),Z7851,Z722⟩,⟨(R Z1630 u24 24),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6450 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3517,(R Z7192 u82 82),(R u84 Z181 84)⟩,⟨(R u84 Z953 84),(R Z4966 u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1868 u108 108),Z5990,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2745 113),Z6590,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z390,Z3716,Z7343,Z390⟩,⟨Z1256,Z5149,Z1256,Z1256⟩,⟨Z2102,Z6108,Z2102,Z2102⟩,⟨(R u113 Z2955 113),(R Z6756 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4002,Z7631,(R u44 Z581 44)⟩,⟨(R Z1419 u20 20),(R (R Z5569 u90 90) u106 106),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2302,(R Z6227 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z6914 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,Z7101,(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1734 u38 38),(R (R Z5824 u48 48) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2607 49),(R Z6488 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3566,(R Z7225 u82 82),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),Z4990,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,Z6027,Z1923,Z1923⟩,⟨Z2806,Z6658,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3771,(R Z7425 u92 92),(R u65 Z441 65)⟩,⟨Z1293,(R Z5418 u90 90),Z1293,Z1293⟩,⟨(R u44 Z2140 44),Z6135,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3002,Z6817,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z621 15),(R Z4134 u90 90),(R Z7657 u92 92),(R u15 Z621 15)⟩,⟨Z1495,Z5607,Z1495,Z1495⟩,⟨Z2354,Z6263,Z2354,Z2354⟩,⟨Z3200,Z6944,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,Z7120,(R u1 Z89 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1796,(R Z5851 u106 106),Z1796,Z1796⟩,⟨Z2658,Z6520,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z286 102),Z3614,(R Z7245 u82 82),(R u102 Z286 102)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5034,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u102 Z1969 102),(R Z6055 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2870,Z6703,Z2870,Z2870⟩⟩,⟨⟨Z482,Z3830,Z7451,Z482⟩,⟨Z1310,(R (R Z5495 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2156,Z6166,Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z6845,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z678,Z4430,Z7695,Z678⟩,⟨Z1512,(R Z5665 u106 106),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6310,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,Z6982,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z7168,Z141⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z1827 44),Z5942,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u84 Z2693 84),Z6555,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3647,(R Z7282 u82 82),(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6728,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z530 15),Z3875,(R Z7577 u92 92),(R u15 Z530 15)⟩,⟨(R Z1389 u92 92),(R Z5531 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u44 Z2245 44),(R Z6199 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3108,Z6891,Z3108,Z3108⟩⟩,⟨⟨Z706,Z4542,Z7758,Z706⟩,⟨(R Z1550 u86 86),Z5730,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),(R Z6404 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z7026,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3291 127),Z7067,(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R (R Z4678 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1652 88),Z5774,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2551 49),(R Z6459 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3528,(R Z7198 u82 82),(R u84 Z186 84)⟩,⟨(R u84 Z1006 84),(R Z4973 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1892 u38 38),Z5995,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u22 Z2766 22),Z6596,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3730,Z7352,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1274,(R Z5165 u106 106),Z1274,Z1274⟩,⟨Z2108,Z6120,Z2108,Z2108⟩,⟨Z2972,(R Z6762 u82 82),Z2972,Z2972⟩⟩,⟨⟨Z586,Z4026,(R Z7635 u92 92),Z586⟩,⟨Z1465,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1465,Z1465⟩,⟨Z2318,(R Z6232 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6919,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3331,Z7106,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4740,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1750 102),(R (R Z5834 u48 48) u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2622 113),Z6494,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3577,(R (R Z7229 u82 82) u92 92),(R u65 Z237 65)⟩,⟨Z1075,(R Z5005 u106 106),Z1075,Z1075⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6034 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2821 63),Z6664,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3794,(R Z7431 u92 92),(R u65 Z450 65)⟩,⟨Z1297,(R (R Z5439 u48 48) u112 112),Z1297,Z1297⟩,⟨Z2144,Z6140,Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6825 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4158,(R Z7665 u92 92),(R u15 Z634 15)⟩,⟨Z1500,Z5630,Z1500,Z1500⟩,⟨(R (R Z2369 u38 38) u48 48),Z6278,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3208,Z6961,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,Z7128,(R u1 Z100 1)⟩,⟨(R u79 Z786 79),Z4836,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R (R Z5858 u48 48) u112 112),Z1808,Z1808⟩,⟨(R Z2670 u20 20),Z6530,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z300,Z3618,(R Z7249 u82 82),Z300⟩,⟨Z1142,(R Z5041 u106 106),Z1142,Z1142⟩,⟨Z1990,Z6062,Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),Z6711,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z486,Z3847,Z7465,Z486⟩,⟨Z1343,Z5507,Z1343,Z1343⟩,⟨(R u44 Z2193 44),(R Z6174 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3068,Z6854,Z3068,Z3068⟩⟩,⟨⟨Z690,Z4466,Z7721,Z690⟩,⟨Z1516,(R Z5688 u106 106),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6316,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,Z6990,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z159,Z3465,Z7172,Z159⟩,⟨Z917,(R (R Z4898 u48 48) u112 112),Z917,Z917⟩,⟨Z1834,Z5959,Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z349,Z3663,(R Z7291 u82 82),Z349⟩,⟨(R u88 Z1217 88),(R Z5114 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2062 104),Z6091,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6733,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3879,Z7584,(R u79 Z544 79)⟩,⟨Z1395,(R Z5539 u90 90),Z1395,Z1395⟩,⟨(R u44 Z2252 44),(R Z6204 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6899,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z710,(R (R Z4573 u48 48) u112 112),Z7768,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6411,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3254 127),Z7034,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3297 127),Z7078,(R u65 Z25 65)⟩,⟨(R u15 Z734 15),Z4706,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5784 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6471 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3540,(R (R Z7215 u82 82) u92 92),(R u1 Z200 1)⟩,⟨(R u22 Z1025 22),(R Z4978 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1897,Z6007,Z1897,Z1897⟩,⟨Z2781,Z6616,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),Z3742,Z7397,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R Z5175 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2130 u106 106),(R Z6124 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,Z6783,Z2984,Z2984⟩⟩,⟨⟨(R Z613 u108 108),Z4042,(R Z7641 u92 92),(R Z613 u108 108)⟩,⟨Z1478,(R (R Z5594 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2338,(R Z6246 u92 92),Z2338,Z2338⟩,⟨Z3188,Z6930,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R Z7110 u92 92),(R u1 Z45 1)⟩,⟨(R u79 Z752 79),(R Z4761 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6500,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3587,(R (R Z7235 u82 82) u92 92),(R u22 Z250 22)⟩,⟨(R u22 Z1084 22),Z5011,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6040,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z462,Z3813,Z7435,Z462⟩,⟨Z1301,Z5465,Z1301,Z1301⟩,⟨(R u44 Z2148 44),Z6154,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3024 63),Z6830,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4186,(R Z7682 u92 92),(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5647 u48 48) u112 112),Z1504,Z1504⟩,⟨(R Z2373 u38 38),Z6284,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3214,(R Z6972 u92 92),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,Z7135,(R u65 Z117 65)⟩,⟨(R u79 Z792 79),(R (R Z4855 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1814,(R (R Z5865 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2681,Z6535,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z309 15),Z3633,(R Z7255 u82 82),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R (R Z5051 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2003,Z6067,Z2003,Z2003⟩,⟨(R u88 Z2889 88),Z6716,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3858,Z7488,(R (R Z508 u90 90) u106 106)⟩,⟨Z1362,(R (R Z5514 u90 90) u106 106),Z1362,Z1362⟩,⟨Z2231,(R (R Z6186 u82 82) u92 92),Z2231,Z2231⟩,⟨(R u44 Z3085 44),Z6881,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z694,(R (R Z4498 u48 48) u112 112),Z7730,Z694⟩,⟨(R u22 Z1520 22),Z5700,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2511 49),Z6334,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),Z6998,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3491,(R Z7177 u82 82),(R Z166 u20 20)⟩,⟨(R Z939 u20 20),Z4908,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1848,(R Z5964 u82 82),Z1848,Z1848⟩,⟨(R u113 Z2727 113),Z6568,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3670,Z7305,(R Z375 u40 40)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5128,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6096,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u49 Z2930 49),Z6746,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3884,Z7588,(R u79 Z555 79)⟩,⟨Z1401,(R (R (R Z5547 u48 48) u90 90) u112 112),Z1401,Z1401⟩,⟨(R u44 Z2262 44),(R Z6218 u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3127 63),(R Z6904 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,Z4578,Z7796,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5747 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z6420,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),(R Z7040 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3263 127),(R Z7049 u82 82),(R u1 Z6 1)⟩,⟨Z719,(R (R (R Z4657 u48 48) u106 106) u112 112),Z7842,Z719⟩,⟨(R Z1627 u24 24),(R Z5761 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),Z6442,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z176,Z3500,(R Z7189 u82 82),Z176⟩,⟨(R u84 Z950 84),Z4919,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1857 104),(R Z5982 u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2739 113),Z6586,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3697,(R Z7332 u92 92),(R u88 Z382 88)⟩,⟨Z1241,(R (R Z5144 u48 48) u112 112),Z1241,Z1241⟩,⟨Z2089,(R Z6103 u82 82),Z2089,Z2089⟩,⟨(R u113 Z2947 113),(R Z6753 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z567,Z3974,Z7609,Z567⟩,⟨Z1413,(R (R Z5566 u90 90) u106 106),Z1413,Z1413⟩,⟨(R (R u44 Z2267 44) u48 48),(R Z6224 u82 82),(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,⟨(R u127 Z3152 127),(R Z6909 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,Z7096,(R u65 Z34 65)⟩,⟨(R u15 Z741 15),(R (R Z4716 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6484 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,(R Z7221 u82 82),(R u1 Z213 1)⟩,⟨Z1064,(R (R Z4987 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u102 Z1906 102),Z6020,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2793 102),Z6624,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,Z7422,(R u65 Z434 65)⟩,⟨Z1290,(R (R Z5187 u48 48) u112 112),Z1290,Z1290⟩,⟨(R u44 Z2137 44),Z6131,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2990,Z6807,Z2990,Z2990⟩⟩,⟨⟨Z618,(R (R Z4106 u48 48) u112 112),(R Z7649 u92 92),Z618⟩,⟨Z1490,(R (R Z5604 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2345,Z6256,Z2345,Z2345⟩,⟨Z3197,Z6940,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R Z7117 u92 92),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R Z4815 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1788,Z1788⟩,⟨Z2647,Z6512,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z277 102),Z3595,(R Z7240 u82 82),(R u102 Z277 102)⟩,⟨(R u22 Z1095 22),Z5019,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6051,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2855,Z6699,Z2855,Z2855⟩⟩,⟨⟨Z478,Z3827,Z7442,Z478⟩,⟨Z1306,(R Z5489 u106 106),Z1306,Z1306⟩,⟨Z2153,Z6162,Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z6838,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4418 u90 90),Z7688,(R u79 Z660 79)⟩,⟨(R u22 Z1509 22),Z5653,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u102 Z2394 102),(R Z6302 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3221,(R Z6979 u92 92),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,Z7159,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4879 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,Z5915,Z1821,Z1821⟩,⟨(R u84 Z2688 84),Z6547,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3642,(R Z7270 u82 82),(R u79 Z328 79)⟩,⟨(R u88 Z1162 88),Z5092,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2010 104),Z6078,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),Z6723,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3868,(R Z7574 u92 92),(R u15 Z518 15)⟩,⟨Z1383,(R Z5522 u90 90),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z6195 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3091 44),Z6888,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z703,Z4522,Z7740,Z703⟩,⟨(R (R Z1547 u86 86) u90 90),Z5716,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z6344,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z7013,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3269 63),Z7055,(R u1 Z12 1)⟩,⟨Z723,(R Z4662 u106 106),Z7852,Z723⟩,⟨(R Z1631 u24 24),(R Z5771 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6452 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z182,Z3519,(R Z7193 u82 82),Z182⟩,⟨Z969,(R Z4968 u90 90),Z969,Z969⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨Z2750,Z6591,Z2750,Z2750⟩⟩,⟨⟨(R u88 Z391 88),Z3725,Z7344,(R u88 Z391 88)⟩,⟨Z1259,(R Z5150 u106 106),Z1259,Z1259⟩,⟨Z2104,Z6110,Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z6758 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z583 44),Z4006,Z7632,(R u44 Z583 44)⟩,⟨Z1447,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1447,Z1447⟩,⟨Z2303,(R Z6228 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z6915 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,Z7103,(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4733,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1735 u38 38),(R (R Z5828 u48 48) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2609 49),(R Z6490 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3572,(R Z7226 u82 82),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R Z4998 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6030,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2808 63),Z6659,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R Z7426 u92 92),(R u65 Z446 65)⟩,⟨Z1294,(R (R Z5424 u90 90) u106 106),Z1294,Z1294⟩,⟨Z2141,Z6136,Z2141,Z2141⟩,⟨(R Z3012 u106 106),(R Z6818 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4138,(R Z7658 u92 92),(R u15 Z622 15)⟩,⟨Z1496,(R Z5610 u106 106),Z1496,Z1496⟩,⟨Z2355,Z6264,Z2355,Z2355⟩,⟨Z3201,Z6945,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,Z7125,(R u1 Z90 1)⟩,⟨(R u15 Z764 15),Z4827,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,(R Z5852 u106 106),Z1798,Z1798⟩,⟨Z2664,Z6524,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z288 102),Z3615,(R Z7246 u82 82),(R u102 Z288 102)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5036 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u102 Z1970 102),(R Z6056 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2880 u40 40),Z6704,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z483,Z3831,Z7452,Z483⟩,⟨Z1311,(R (R Z5503 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6846,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z684,(R (R Z4454 u48 48) u112 112),Z7696,Z684⟩,⟨Z1513,(R (R Z5668 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6311,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,Z6983,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z148,Z3460,Z7169,Z148⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨Z2694,Z6556,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z343 79),Z3649,(R Z7288 u82 82),(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5105 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6087,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 Z2902 104),Z6729,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3876,Z7578,(R u15 Z531 15)⟩,⟨(R Z1390 u92 92),(R Z5532 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u44 Z2246 44),(R Z6200 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3118 u108 108),Z6895,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z707,Z4550,Z7765,Z707⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5733 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),Z6406,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z7031,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3292 127),Z7069,(R u65 Z21 65)⟩,⟨(R u15 Z730 15),(R (R Z4680 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u92 92),(R (R Z5775 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2568 113),(R Z6460 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3531,(R Z7199 u82 82),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4975 u48 48) u90 90) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1893 u38 38),Z5996,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u22 Z2768 22),Z6600,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3732,Z7374,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1277,(R (R Z5168 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2109,(R Z6121 u92 92),Z2109,Z2109⟩,⟨Z2977,(R Z6763 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z593,Z4030,(R Z7637 u92 92),Z593⟩,⟨Z1469,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1469,Z1469⟩,⟨Z2326,Z6236,Z2326,Z2326⟩,⟨Z3175,(R Z6920 u92 92),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R Z7107 u92 92),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R Z4744 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1751 102),(R Z5838 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2623 113),Z6495,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3579,(R (R Z7230 u82 82) u92 92),(R u65 Z239 65)⟩,⟨(R u22 Z1081 22),(R (R Z5008 u48 48) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u102 Z1956 102),(R Z6035 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),Z6666,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3795,(R Z7432 u92 92),(R u65 Z452 65)⟩,⟨Z1298,(R (R Z5450 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2145,Z6146,Z2145,Z2145⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6827 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4162 u106 106),(R Z7674 u92 92),(R u79 Z645 79)⟩,⟨Z1501,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1501,Z1501⟩,⟨(R (R Z2370 u38 38) u48 48),Z6280,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3209,Z6968,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,Z7131,(R u1 Z104 1)⟩,⟨(R u79 Z787 79),Z4839,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,(R (R Z5859 u48 48) u112 112),Z1809,Z1809⟩,⟨(R Z2671 u20 20),Z6531,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z302 15),Z3619,(R Z7251 u82 82),(R u15 Z302 15)⟩,⟨(R Z1150 u24 24),(R (R Z5043 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1999 u40 40),Z6063,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6712,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z496,Z3848,Z7484,Z496⟩,⟨Z1355,(R Z5509 u90 90),Z1355,Z1355⟩,⟨Z2215,(R Z6176 u82 82),Z2215,Z2215⟩,⟨Z3071,Z6855,Z3071,Z3071⟩⟩,⟨⟨Z691,Z4470,Z7727,Z691⟩,⟨(R u22 Z1517 22),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6319,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,Z6991,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3467,(R Z7173 u82 82),(R Z162 u20 20)⟩,⟨Z934,(R (R Z4899 u48 48) u112 112),Z934,Z934⟩,⟨(R u44 Z1838 44),Z5960,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2713 49),Z6563,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z353,Z3665,(R Z7292 u82 82),Z353⟩,⟨(R u88 Z1218 88),Z5116,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2063 104),Z6092,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2912,(R Z6736 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z3880,Z7585,(R u79 Z545 79)⟩,⟨Z1397,(R Z5540 u90 90),Z1397,Z1397⟩,⟨(R u44 Z2256 44),(R Z6210 u82 82),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6900,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z711,(R (R Z4574 u48 48) u112 112),Z7792,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5739 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6415,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3255 127),Z7035,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3299 127),Z7079,(R u65 Z26 65)⟩,⟨(R u15 Z735 15),(R (R Z4709 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5785 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6472 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3542,(R Z7216 u82 82),(R u1 Z201 1)⟩,⟨Z1037,Z4980,Z1037,Z1037⟩,⟨(R u102 Z1899 102),Z6008,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2782 102),Z6619,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R Z7411 u92 92),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z5176 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2131 u106 106),Z6126,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,Z6784,Z2986,Z2986⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4046,(R Z7642 u92 92),(R (R Z614 u92 92) u108 108)⟩,⟨Z1479,Z5597,Z1479,Z1479⟩,⟨Z2339,(R Z6248 u92 92),Z2339,Z2339⟩,⟨Z3191,(R Z6934 u92 92),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R Z7112 u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),(R (R Z4764 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,(R Z5844 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6503,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3589,(R (R Z7236 u82 82) u92 92),(R u22 Z259 22)⟩,⟨(R u22 Z1085 22),(R Z5014 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6042,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2847 127),Z6692,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z466,Z3814,Z7436,Z466⟩,⟨Z1302,(R Z5466 u106 106),Z1302,Z1302⟩,⟨(R u44 Z2149 44),Z6155,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3025 63),Z6833,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4354 u48 48) u112 112),(R Z7683 u92 92),(R u79 Z656 79)⟩,⟨(R u22 Z1505 22),(R (R Z5648 u48 48) u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6288,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3215,(R Z6973 u92 92),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,Z7136,(R u65 Z118 65)⟩,⟨(R Z810 u112 112),Z4857,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1815,(R (R Z5869 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u84 Z2682 84),Z6536,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3635,(R Z7256 u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),(R (R Z5052 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2004 104),Z6068,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),(R Z6719 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3860,(R Z7567 u92 92),(R (R Z509 u90 90) u106 106)⟩,⟨Z1364,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1364,Z1364⟩,⟨Z2235,(R (R Z6188 u82 82) u92 92),Z2235,Z2235⟩,⟨Z3086,Z6882,Z3086,Z3086⟩⟩,⟨⟨Z695,Z4502,Z7731,Z695⟩,⟨Z1529,(R (R Z5703 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2514 49),Z6336,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z6999,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3493,(R Z7178 u82 82),(R Z167 u20 20)⟩,⟨(R Z940 u20 20),Z4910,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1850 104),Z5966,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2731 113),Z6571,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3680,(R Z7320 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5134 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6098,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3885,Z7595,(R u79 Z556 79)⟩,⟨Z1404,(R Z5548 u90 90),Z1404,Z1404⟩,⟨(R (R u44 Z2263 44) u48 48),(R Z6219 u82 82),(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,⟨(R u63 Z3128 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R (R Z4634 u48 48) u112 112),Z7815,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5748 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6428,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39700 ok39700)
