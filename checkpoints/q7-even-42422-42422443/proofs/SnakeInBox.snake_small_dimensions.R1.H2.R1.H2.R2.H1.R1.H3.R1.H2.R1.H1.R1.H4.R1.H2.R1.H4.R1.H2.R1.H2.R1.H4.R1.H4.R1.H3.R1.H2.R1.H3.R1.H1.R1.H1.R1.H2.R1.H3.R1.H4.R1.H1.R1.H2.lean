import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s23592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116992774085738550) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 9150422829054728552500) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 81373255860236) (lf 119311441748167) (lf 119311441748167)) (lf 16980598971)) (node (node (lf 11476770955) (lf 7379517363785671557136) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 963882476215320652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369885) (lf 8707854076080038838292) (lf 8389369885) (lf 8389369885)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 105558351282200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1004413777510744084) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 129753781469226) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 10537312397) (lf 864790088797028396) (lf 10537312397) (lf 10537312397)) (node (lf 59928551710733) (lf 6051162634893771505672) (lf 59928551710733) (lf 59928551710733)) (lf 16577880243) (lf 3359103))) (node (node (node (lf 1089541) (lf 131952334995534) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 1116991671688085556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8120901719) (lf 765688909446594572) (lf 8120901719) (lf 8120901719)) (lf 139105067180253)) (node (node (lf 81000834017446539126980612) (lf 8855355968876922372112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 138546787287118) (lf 134702322458773) (lf 134702322458773)) (node (lf 761889) (lf 108862657576996) (lf 761889) (lf 761889)) (lf 3293461)) (node (node (lf 98966516703364) (lf 131948912164888) (lf 98966516703364) (lf 98966516703364)) (node (lf 15302459524) (lf 1062972118612672548) (lf 15302459524) (lf 15302459524)) (node (lf 68726792478765) (lf 111063962566726) (lf 68726792478765) (lf 68726792478765)) (lf 3293523)) (node (node (lf 1564827) (lf 102260219002924) (lf 1564827) (lf 1564827)) (node (lf 7449731143) (lf 6272631650169745866760) (lf 7449731143) (lf 7449731143)) (lf 139104933028069) (lf 1134996725959720976))) (node (node (node (lf 1351813) (lf 79170474541072) (lf 1351813) (lf 1351813)) (node (lf 11142328850567594819598) (lf 900825483825446976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16644776150) (lf 9003001976861882023948) (lf 16644776150) (lf 16644776150)) (lf 2105595)) (node (node (lf 3154255887) (lf 8855419019271705673744) (lf 3154255887) (lf 3154255887)) (node (lf 12550824107) (lf 9150666042126304673878) (lf 12550824107) (lf 12550824107)) (node (lf 1990819) (lf 945846088681275428) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 10330573011789929414664) (lf 1134992876326191132) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7047028807) (lf 14966898758) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590605) (lf 14764802140) (lf 139104127590605) (lf 139104127590605)) (lf 3162467)) (node (node (lf 4362346513) (lf 112155421147180) (lf 4362346513) (lf 4362346513)) (node (lf 50033618231379) (lf 7748398197666958622728) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803) (lf 100066497314860))) (node (node (node (lf 1677860873) (lf 900799095143497744) (lf 1677860873) (lf 1677860873)) (node (lf 131954281660560) (lf 918844280381472840) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191345281055680184474) (lf 9002776801278559600660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067569)) (node (node (lf 10805715085) (lf 5234851864) (lf 10805715085) (lf 10805715085)) (node (lf 16980123829) (lf 1004384090159480844) (lf 16980123829) (lf 16980123829)) (node (lf 7047274535) (lf 111061815083046) (lf 7047274535) (lf 7047274535)) (lf 3424565)) (node (node (lf 14698373275) (lf 8855355975473992138780) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 1004418179181199434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 1062970465587101788) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 1351717) (lf 136347495596076) (lf 1351717) (lf 1351717)) (node (lf 48933972369429) (lf 909801898499457032) (lf 48933972369429) (lf 48933972369429)) (lf 141303956283609) (lf 963865988708352046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520767034) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 900818887158333492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164807) (lf 7748371178268217606156) (lf 135804116164807) (lf 135804116164807)) (lf 16846250171)) (node (node (lf 13624369291) (lf 8855274904083629555728) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 981896874993287244) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733389981) (lf 8707610890496253411364) (lf 121510733389981) (lf 121510733389981)) (lf 3285391)) (node (node (lf 46731190542357) (lf 109956397858840) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581217) (lf 1062972117538930708) (lf 1581217) (lf 1581217)) (node (lf 16040960235) (lf 9002920928561263624234) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 270363) (lf 1080962874132037676) (lf 270363) (lf 270363)) (node (lf 59929625468941) (lf 7453115184498247565320) (lf 59929625468941) (lf 59929625468941)) (lf 2007157) (lf 10939293740))) (node (node (node (lf 1409392645) (lf 119857706909780) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 1116991671688134708) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5973385289) (lf 118756651761676) (lf 5973385289) (lf 5973385289)) (lf 17249050869)) (node (node (lf 112710479093899) (lf 963849490866487312) (lf 112710479093899) (lf 112710479093899)) (node (lf 11437512784544503480342) (lf 1117024657037197390) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 942187) (lf 120957285662756) (lf 942187) (lf 942187)) (lf 3490073)) (node (node (lf 5838675991) (lf 131948912214040) (lf 5838675991) (lf 5838675991)) (node (lf 47834057990151) (lf 1004413778718703654) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792233005) (lf 134153707094086) (lf 68726792233005) (lf 68726792233005)) (lf 3408215)) (node (node (lf 1826967) (lf 105558351282220) (lf 1826967) (lf 1826967)) (node (lf 647241) (lf 7453223270889304653832) (lf 647241) (lf 647241)) (lf 1135043461982863588) (lf 10939383832))) (node (node (node (lf 9597689991) (lf 1134986279256260624) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 9150503900445091135552) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 90169885884436) (lf 1794139) (lf 1794139)) (lf 2105535)) (node (node (lf 9731956871) (lf 9298275985030361579536) (lf 9731956871) (lf 9731956871)) (node (lf 16845856939) (lf 1004392885984198664) (lf 16845856939) (lf 16845856939)) (node (lf 7852597349) (lf 972867686445547556) (lf 7852597349) (lf 7852597349)) (lf 3211559)) (node (node (lf 3959660571) (lf 8855274910680699322396) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 14967046232) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416012) (lf 16375513192) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3178857)) (node (node (lf 12953329821) (lf 1080976068271767596) (lf 12953329821) (lf 12953329821)) (node (lf 102158438002440724053245970) (lf 9002812823478508863496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279) (lf 10939383852))) (node (node (node (lf 110510650499205) (lf 1080943082922672144) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439150206995) (lf 109956800561224) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810525) (lf 118757188632596) (lf 1810525) (lf 1810525)) (lf 1056889)) (node (node (lf 3422724115) (lf 136347495268376) (lf 3422724115) (lf 3422724115)) (node (lf 138551351525556) (lf 1004413776973873164) (lf 138551351525556) (lf 138551351525556)) (node (lf 16040911015) (lf 11140923430) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 51129237020685) (lf 981870486714171420) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410282221707) (lf 1099000918181838922) (lf 120410282221707) (lf 120410282221707)) (lf 17248952557) (lf 3375481)) (node (node (lf 88255274414894044026257412) (lf 1117010363385823276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327672078421) (lf 8707809033486695284744) (lf 64327672078421) (lf 64327672078421)) (lf 136905708437720) (lf 1135002774548742190)))) (node (node (node (node (lf 1335429) (lf 112161125417036) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 918833285265195060) (lf 7046750245) (lf 7046750245)) (node (lf 9076798002144061571222) (lf 8707601870102859120652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329366109)) (node (node (lf 24740152582155) (lf 8855301925681393827856) (lf 24740152582155) (lf 24740152582155)) (node (lf 12148170901) (lf 9150548943038434689100) (lf 12148170901) (lf 12148170901)) (node (lf 121510666272924) (lf 7748398213060121411620) (lf 121510666272924) (lf 121510666272924)) (lf 3293449)) (node (node (lf 83418980840616371454885892) (lf 1117002666804314136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 680003) (lf 1004400584444756004) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 9003001993354556440618) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 10551816850932691550222) (lf 900819985864507436) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 121509793849485) (lf 8707493781512778776584) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867061) (lf 837759150552727568))) (node (node (node (lf 10000343173) (lf 1117010366271782998) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 864791189650931766) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972287513) (lf 134149814779916) (lf 48933972287513) (lf 48933972287513)) (lf 16980549869)) (node (node (lf 112710479093893) (lf 1134986279256702992) (lf 112710479093893) (lf 112710479093893)) (node (lf 855784546461073558) (lf 1080981565829988436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925349) (lf 7748524313849688014884) (lf 1925349) (lf 1925349)) (lf 3473693)) (node (node (lf 12282159239) (lf 1135026961187029016) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 14966669354) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824868412175078228012) (lf 134153975529546) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3318163)) (node (node (lf 1318945) (lf 1080969471201902636) (lf 1318945) (lf 1318945)) (node (lf 630857) (lf 8707601867903835865096) (lf 630857) (lf 630857)) (lf 1135041812513980596) (lf 89620667007004))) (node (node (node (lf 11208351879) (lf 702640711941718032) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1135012667535769664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696388745191374874) (lf 8707601874500905631764) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2023663)) (node (node (lf 783705509597364358) (lf 1080949679992307736) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227823600260169882) (lf 1004411577682149384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 9003001990056021557284) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 10537361555) (lf 8855301932278463594524) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745161) (lf 15839518828) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 1098987168515031110) (lf 7584211023) (lf 7584211023)) (lf 3195245)) (node (node (lf 303139) (lf 117653516173356) (lf 303139) (lf 303139)) (node (lf 133605092909203) (lf 118756383326216) (lf 133605092909203) (lf 133605092909203)) (lf 16577650871) (lf 136350381572140))) (node (node (node (lf 109960827576454) (lf 783705505234534416) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617462112403) (lf 963880277192114248) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869853) (lf 134150351650836) (lf 6241869853) (lf 6241869853)) (lf 1056833)) (node (node (lf 10403094675) (lf 1080962874132037656) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 105012756545548) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 945847188192903206) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 1080949679992766492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128656552321162) (lf 1099000918718709842) (lf 128656552321162) (lf 128656552321162)) (lf 7852679219) (lf 3539321)) (node (node (lf 1026919682161262724) (lf 1117024657037197356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12544308438262711230546) (lf 8707836055084459556872) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8389615731) (lf 1080962877555081268)))) (node (node (node (node (lf 1204363) (lf 5637783619) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9150503893848021368884) (lf 1400875) (lf 1400875)) (node (lf 5973401685) (lf 93467883945996) (lf 5973401685) (lf 5973401685)) (lf 14020088513050675347548)) (node (node (lf 24740957888517) (lf 8855337954478412857360) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573461) (lf 117653516222542) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 8707628904894762926116) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 85771907383428) (lf 1080976068271767576) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369609349) (lf 1004413778584485924) (lf 15369609349) (lf 15369609349)) (node (lf 15772246187) (lf 11946229810) (lf 15772246187) (lf 15772246187)) (lf 3211601)) (node (node (lf 1564833) (lf 1080963973643681836) (lf 1564833) (lf 1564833)) (node (lf 15906480269) (lf 81372987424776) (lf 15906480269) (lf 15906480269)) (lf 112434676543674628493180980) (lf 89619862028304))) (node (node (node (lf 11074117765) (lf 810727101253746704) (lf 11074117765) (lf 11074117765)) (node (lf 1351139264859291684) (lf 8855337977568157040698) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8120901657) (lf 945832894541742092) (lf 8120901657) (lf 8120901657)) (lf 1056887)) (node (node (lf 918820095555379338) (lf 1116971880478834704) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653868811560468630) (lf 1135026961187029076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 8117477209723059650596) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 48929945346057) (lf 85767141818396) (lf 48929945346057) (lf 48929945346057)) (node (lf 126457260597382) (lf 14966734898) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104127639757) (lf 120960775323736) (lf 139104127639757) (lf 139104127639757)) (lf 3473761)) (node (node (lf 270365) (lf 109956397858860) (lf 270365) (lf 270365)) (node (lf 598033) (lf 8117315064743311228936) (lf 598033) (lf 598033)) (lf 8121147495) (lf 981874339434151964))) (node (node (node (lf 13356032135) (lf 9297861653864642740240) (lf 13356032135) (lf 13356032135)) (node (lf 16174817425) (lf 1116998268757901376) (lf 16174817425) (lf 16174817425)) (node (lf 121510733439131) (lf 6567806583544469602324) (lf 121510733439131) (lf 121510733439131)) (lf 1958079)) (node (node (lf 9731956877) (lf 100059182366744) (lf 9731956877) (lf 9731956877)) (node (lf 12550840477) (lf 1004423672310235144) (lf 12550840477) (lf 12550840477)) (node (lf 2007269) (lf 93469628776486) (lf 2007269) (lf 2007269)) (lf 3440943)) (node (node (lf 12550627475) (lf 918820091125661724) (lf 12550627475) (lf 12550627475)) (node (lf 14564270217) (lf 1004421477447696454) (lf 14564270217) (lf 14564270217)) (node (lf 16175194287) (lf 1098993765584797778) (lf 16175194287) (lf 16175194287)) (lf 3342701)) (node (node (lf 1351843) (lf 138546787237932) (lf 1351843) (lf 1351843)) (node (lf 133055538421906) (lf 134149546344456) (lf 133055538421906) (lf 133055538421906)) (lf 13872496543863466164312) (lf 837765199141748782))) (node (node (node (lf 5033271307) (lf 8043591143241168617488) (lf 5033271307) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 9150548940839411433544) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369941) (lf 8707809040083765051412) (lf 8389369941) (lf 8389369941)) (lf 17249018097)) (node (node (lf 14161207443) (lf 900822184887795736) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 1004393986301149204) (lf 1581247) (lf 1581247)) (node (lf 8121098345) (lf 111062083518506) (lf 8121098345) (lf 8121098345)) (lf 3473729)) (node (node (lf 121506572230797) (lf 8855419025868775440412) (lf 121506572230797) (lf 121506572230797)) (node (lf 6241755211) (lf 1062972122370768988) (lf 6241755211) (lf 6241755211)) (lf 16846332147) (lf 3391869)) (node (node (lf 3154436103) (lf 864786791604420654) (lf 3154436103) (lf 3154436103)) (node (lf 65426781003847) (lf 1062924286098735112) (lf 65426781003847) (lf 65426781003847)) (lf 8255135803) (lf 864791194952532022))))) (node (node (node (node (node (lf 90117) (lf 1135007172595253302) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 864790090139303988) (lf 127005875298439) (lf 127005875298439)) (node (lf 135804250415315) (lf 6125057699778824273932) (lf 135804250415315) (lf 135804250415315)) (lf 16846315739)) (node (node (lf 13624254603) (lf 9297978747454954586128) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1080976068271784012) (lf 1482805) (lf 1482805)) (node (lf 51132995575837) (lf 6272640672762163413028) (lf 51132995575837) (lf 51132995575837)) (lf 3187075)) (node (node (lf 1220629) (lf 105558753935384) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 1004418175557320724) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315742795) (lf 134151828045866) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 14832345237) (lf 900818886352863276) (lf 14832345237) (lf 14832345237)) (node (lf 7315628109) (lf 6272523563778688778248) (lf 7315628109) (lf 7315628109)) (lf 16846315731) (lf 3383707))) (node (node (node (lf 872488965) (lf 136350381572174) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 1135006070466002996) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973401625) (lf 97865930522636) (lf 5973401625) (lf 5973401625)) (lf 16980599021)) (node (node (lf 81000834017453136196747268) (lf 9150503874056812068880) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098977826827436180) (lf 1080981565829988430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1585337443753328672) (lf 111061680865316) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3326229)) (node (node (lf 1237015) (lf 136347495546904) (lf 1237015) (lf 1237015)) (node (lf 15302492292) (lf 1099000915631702052) (lf 15302492292) (lf 15302492292)) (node (lf 62129722662957) (lf 118760544075846) (lf 62129722662957) (lf 62129722662957)) (lf 3342675)) (node (node (lf 1826971) (lf 1080966172666970156) (lf 1826971) (lf 1826971)) (node (lf 5302181903) (lf 6567779555349635563528) (lf 5302181903) (lf 5302181903)) (lf 139104933028021) (lf 10939105304))) (node (node (node (lf 2617319431) (lf 963849490866044944) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 7896107289032050409536) (lf 11745452199) (lf 11745452199)) (node (lf 136354006221000) (lf 1062926485121990668) (lf 136354006221000) (lf 136354006221000)) (lf 2105591)) (node (node (lf 3154239495) (lf 9298140877041540218896) (lf 3154239495) (lf 3154239495)) (node (lf 12550824091) (lf 122609103093823) (lf 12550824091) (lf 12550824091)) (node (lf 1089999768121016482) (lf 8707809048879858073636) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3260709)) (node (node (lf 10330573015638421454856) (lf 7084333436405832597532) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4899528713) (lf 14966931530) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007368016167116) (lf 129757136912476) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195235)) (node (node (lf 270353) (lf 112155823800364) (lf 270353) (lf 270353)) (node (lf 63227623530515) (lf 765686710423339016) (lf 63227623530515) (lf 63227623530515)) (lf 16712130791) (lf 102265520603180))) (node (node (node (lf 4899151881) (lf 918813493921415184) (lf 4899151881) (lf 4899151881)) (node (lf 16107700368) (lf 918844280784126024) (lf 16107700368) (lf 16107700368)) (node (lf 9224371956933029675162) (lf 97866467393556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893)) (node (node (lf 10805715081) (lf 5637505048) (lf 10805715081) (lf 10805715081)) (node (lf 16980123805) (lf 1004392886252634124) (lf 16980123805) (lf 16980123805)) (node (lf 7449927719) (lf 115459861659686) (lf 7449927719) (lf 7449927719)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 9298077833243826683932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 1004421477716131914) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194665) (lf 9003074078436385194076) (lf 7584194665) (lf 7584194665)) (lf 3178869)) (node (node (lf 3557138469) (lf 138546787287084) (lf 3557138469) (lf 3557138469)) (node (lf 64327672045651) (lf 8707773004689676255240) (lf 64327672045651) (lf 64327672045651)) (lf 1153058410315284696) (lf 981880387217866798)))) (node (node (node (node (lf 1106053) (lf 105564055650368) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 7896107282434980642868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118211661586583) (lf 7969732107153134878732) (lf 118211661586583) (lf 118211661586583)) (lf 16846119099)) (node (node (lf 13624500363) (lf 7379562399781945344016) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 1080976068271833164) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766813) (lf 93469494558756) (lf 139103053766813) (lf 139103053766813)) (lf 3293443)) (node (node (lf 46732801155093) (lf 109956800512024) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105537) (lf 1099000914557960212) (lf 2105537) (lf 2105537)) (node (lf 16846266603) (lf 945849387216158762) (lf 16846266603) (lf 16846266603)) (lf 3342663)) (node (node (lf 270359) (lf 1116991671687872556) (lf 270359) (lf 270359)) (node (lf 14832738507) (lf 7748263089678137262088) (lf 14832738507) (lf 14832738507)) (lf 66528306159701) (lf 10939383875))) (node (node (node (lf 2483134469) (lf 131948912214051) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 9150566944242804670516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120901717) (lf 120955675049996) (lf 8120901717) (lf 8120901717)) (lf 141304224653533)) (node (node (lf 86321394720901) (lf 981863889644404752) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617327796375) (lf 1135039055815114830) (lf 100617327796375) (lf 100617327796375)) (node (lf 942147) (lf 11006705700) (lf 942147) (lf 942147)) (lf 3375389)) (node (node (lf 5838921751) (lf 136347495596056) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768226848834) (lf 1004423674323501094) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630630988) (lf 118760812511306) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424599)) (node (node (lf 1564815) (lf 105558753935404) (lf 1564815) (lf 1564815)) (node (lf 925775) (lf 7748371176069194350600) (lf 925775) (lf 925775)) (lf 9298276040563618513076) (lf 117658683621400))) (node (node (node (lf 10134560903) (lf 702640709660016656) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 105558754050112) (lf 16040452263) (lf 16040452263)) (node (lf 51133398278219) (lf 7453223277486374420500) (lf 51133398278219) (lf 51133398278219)) (lf 2056439)) (node (node (lf 11745239183) (lf 85764859985944) (lf 11745239183) (lf 11745239183)) (node (lf 16845856923) (lf 1004393985495842824) (lf 16845856923) (lf 16845856923)) (node (lf 7047258149) (lf 8707836070477622345764) (lf 7047258149) (lf 7047258149)) (lf 3424553)) (node (node (lf 6107144219) (lf 864776895597117468) (lf 6107144219) (lf 6107144219)) (node (lf 7047159881) (lf 14967079004) (lf 7047159881) (lf 7047159881)) (node (lf 1135037413930598604) (lf 134156257230956) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211625)) (node (node (lf 12953329809) (lf 1117004865827602476) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020455122562727954) (lf 108860778528776) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247) (lf 10939433004))) (node (node (node (lf 79174032212100) (lf 1116971880478507024) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878454323) (lf 963880277192065096) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241869909) (lf 120956211920916) (lf 6241869909) (lf 6241869909)) (lf 8658034753)) (node (node (lf 5570207763) (lf 900818886352863256) (lf 5570207763) (lf 5570207763)) (node (lf 138551351525532) (lf 1004418175020449804) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577781959) (lf 129753513033766) (lf 16577781959) (lf 16577781959)) (lf 3473723)) (node (node (lf 10477894764999764770828) (lf 1080949679992717340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129206375243915) (lf 1004421478253002834) (lf 129206375243915) (lf 129206375243915)) (lf 140753663541484) (lf 3424633)) (node (node (lf 98967120789636) (lf 1080983764853276716) (lf 98967120789636) (lf 98967120789636)) (node (lf 51133264076821) (lf 9002956938666584981512) (lf 51133264076821) (lf 51133264076821)) (lf 140754200477912) (lf 819754099167117364)))) (node (node (node (node (lf 1138823) (lf 112155823800355) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 918833285667848244) (lf 7046750217) (lf 7046750217)) (node (lf 9076798002144061472918) (lf 9002749775282748817420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025499227619436)) (node (node (lf 24740152582149) (lf 9298023783451228373008) (lf 24740152582149) (lf 24740152582149)) (node (lf 16443154611) (lf 8855419052257054507084) (lf 16443154611) (lf 16443154611)) (node (lf 138553297944732) (lf 7969759141945038684196) (lf 138553297944732) (lf 138553297944732)) (lf 3178765)) (node (node (lf 99516339626131) (lf 1135017065582231576) (lf 99516339626131) (lf 99516339626131)) (node (lf 15369609417) (lf 12819136548) (lf 15369609417) (lf 15369609417)) (node (lf 16040943787) (lf 1062942977796407338) (lf 16040943787) (lf 16040943787)) (lf 3293515)) (node (node (lf 1319067) (lf 918834384642424876) (lf 1319067) (lf 1319067)) (node (lf 130305886871693) (lf 9002641686692668473352) (lf 130305886871693) (lf 130305886871693)) (lf 66528305913909) (lf 864780748316999696))) (node (node (node (lf 11074084997) (lf 1080983768276009050) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 1135007169977630774) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426865689) (lf 891789699013197836) (lf 66526426865689) (lf 66526426865689)) (lf 16980549853)) (node (node (lf 702640716170477700) (lf 963849490866536464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107989974220161190) (lf 1117010363385823316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990885) (lf 8117459195324550135844) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 14429642887) (lf 1117024657037197336) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 1004413778987139114) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623227781164) (lf 118761349382226) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3375457)) (node (node (lf 2214830105) (lf 1116998268757737516) (lf 2214830105) (lf 2214830105)) (node (lf 925773) (lf 9002749773083725561864) (lf 925773) (lf 925773)) (lf 1135043461982748852) (lf 783715955829489692))) (node (node (node (lf 13355835527) (lf 702640712344371216) (lf 13355835527) (lf 13355835527)) (node (lf 12953444497) (lf 963875879145603136) (lf 12953444497) (lf 12953444497)) (node (lf 12765696388745191309338) (lf 9002749779680795328532) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2023647)) (node (node (lf 1187857) (lf 1116978477548142616) (lf 1187857) (lf 1187857)) (node (lf 12953542837) (lf 1004413776705437704) (lf 12953542837) (lf 12953542837)) (node (lf 16443613413) (lf 1062939679261524004) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 10537361547) (lf 9150449837458353291292) (lf 10537361547) (lf 10537361547)) (node (lf 14564270279) (lf 16376389748) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 1062960569982451786) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 319523) (lf 119852807864364) (lf 319523) (lf 319523)) (node (lf 133055538446547) (lf 120955406614536) (lf 133055538446547) (lf 133055538446547)) (lf 2039929) (lf 138549404860460))) (node (node (node (lf 109960827576452) (lf 7379508356586416799760) (lf 109960827576452) (lf 109960827576452)) (node (lf 133602945179827) (lf 1080973869248577608) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398294557) (lf 909808495569223700) (lf 51133398294557) (lf 51133398294557)) (lf 17249050873)) (node (node (lf 12013707411) (lf 1116991671687872536) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 1062972117002059788) (lf 516155) (lf 516155)) (node (lf 7584161895) (lf 990883184466690086) (lf 7584161895) (lf 7584161895)) (lf 3375425)) (node (node (lf 10478164982626875768844) (lf 1116978477548601372) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1053962173263995018) (lf 1004423677678944344) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 7986896947) (lf 3187075)) (node (node (lf 1026919682161262724) (lf 1135039055815114796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762974726248130400632852) (lf 990866691792273416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615707) (lf 1116991671687872547)))) (node (node (node (node (lf 1335435) (lf 117658683621454) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 98961684283444) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426882133) (lf 7305676342096147333132) (lf 66526426882133) (lf 66526426882133)) (lf 14020102025498824900700)) (node (node (lf 42334217805837) (lf 9298059812248247402512) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056213) (lf 119852807913550) (lf 12148056213) (lf 12148056213)) (node (lf 1827031) (lf 97867541135396) (lf 1827031) (lf 1827031)) (lf 3457297)) (node (node (lf 98966516703378) (lf 1117004865827602456) (lf 98966516703378) (lf 98966516703378)) (node (lf 15302492360) (lf 1004418176631062564) (lf 15302492360) (lf 15302492360)) (node (lf 9224444023324234301610) (lf 129754318340146) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244369)) (node (node (lf 1826977) (lf 1116992771199516716) (lf 1826977) (lf 1826977)) (node (lf 130306960629901) (lf 7748299118475156291592) (lf 130306960629901) (lf 130306960629901)) (lf 139104933028083) (lf 981874338628845584))) (node (node (node (lf 1155205) (lf 864770297587499024) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 102260219166778) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 972854492306014220) (lf 66526426767385) (lf 66526426767385)) (lf 1007735)) (node (node (lf 918820095354028164) (lf 1134986279256752144) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1531963) (lf 1117024657037197396) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 8707773020082839044132) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 48929945329673) (lf 85767544471580) (lf 48929945329673) (lf 48929945329673)) (node (lf 1035945575462789254) (lf 1004413779524010034) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 14496366680) (lf 139104396091621) (lf 139104396091621)) (lf 3490145)) (node (node (lf 2214797329) (lf 109956800512044) (lf 2214797329) (lf 2214797329)) (node (lf 925713) (lf 8707610875103090622472) (lf 925713) (lf 925713)) (lf 8121147479) (lf 1080953531236483100))) (node (node (node (lf 7305658333200028598407) (lf 810727101253910544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886327440) (lf 1135012667535818816) (lf 12886327440) (lf 12886327440)) (node (lf 138003542139083) (lf 93468420816916) (lf 138003542139083) (lf 138003542139083)) (lf 9445859000902036996286)) (node (node (lf 9731956873) (lf 105557411594264) (lf 9731956873) (lf 9731956873)) (node (lf 16980074677) (lf 105012488110088) (lf 16980074677) (lf 16980074677)) (node (lf 16443547813) (lf 765703203097755686) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 14698111123) (lf 918820091528314908) (lf 14698111123) (lf 14698111123)) (node (lf 118760746303624) (lf 1004423676470984774) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040943791) (lf 9003074072938827055186) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 1368227) (lf 117653516222508) (lf 1368227) (lf 1368227)) (node (lf 1089990970954113170) (lf 7748524298456525225992) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 13872528070710259417176) (lf 864786796906020910))) (node (node (node (lf 5033517067) (lf 8855247882485865283600) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 9150666034429723279432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241820701) (lf 9002956945263654748180) (lf 6241820701) (lf 6241820701)) (lf 17249018049)) (node (node (lf 12013756563) (lf 1116994970222805016) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 1004396185324437524) (lf 1564859) (lf 1564859)) (node (lf 7584161865) (lf 118758665027626) (lf 7584161865) (lf 7584161865)) (lf 3506497)) (node (node (lf 14832345243) (lf 9298140883638609985564) (lf 14832345243) (lf 14832345243)) (node (lf 7315497035) (lf 1099000919389798492) (lf 7315497035) (lf 7315497035)) (lf 16443662547) (lf 3416479)) (node (node (lf 6912598055) (lf 918829986730311726) (lf 6912598055) (lf 6912598055)) (node (lf 47834326425623) (lf 1098953083654569992) (lf 47834326425623) (lf 47834326425623)) (lf 16980599027) (lf 100066497511478))))) (node (node (node (node (node (lf 548869) (lf 864793393975787578) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 9150449850652492824628) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311441748119) (lf 90169349013516) (lf 119311441748119) (lf 119311441748119)) (lf 16846315707)) (node (node (lf 11476787339) (lf 837748700763078672) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 1117004865827618892) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556701) (lf 91270471270436) (lf 68725718556701) (lf 68725718556701)) (lf 3219847)) (node (node (lf 15944596496403) (lf 1080969471201902616) (lf 15944596496403) (lf 15944596496403)) (node (lf 1441222253865320480) (lf 1004421474092253204) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742763) (lf 891806191687614506) (lf 7315742763) (lf 7315742763)) (lf 3227975)) (node (node (lf 14832345229) (lf 98961684070444) (lf 14832345229) (lf 14832345229)) (node (lf 6241755149) (lf 76974940848136) (lf 6241755149) (lf 6241755149)) (lf 16846315699) (lf 3506559))) (node (node (node (lf 1409359877) (lf 138549404860494) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 981883680853753908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106505241) (lf 108861046964236) (lf 48934106505241) (lf 48934106505241)) (lf 16980599005)) (node (node (lf 86321394720907) (lf 9298077826646756917264) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512784544503578662) (lf 1080983764853276750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 876645) (lf 115459727441956) (lf 876645) (lf 876645)) (lf 3408153)) (node (node (lf 1677910023) (lf 138546787237912) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 12819152934) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 13288407110) (lf 68727060930605) (lf 68727060930605)) (lf 3424597)) (node (node (lf 1237135) (lf 900825483422728236) (lf 1237135) (lf 1237135)) (node (lf 647245) (lf 90169080578056) (lf 647245) (lf 647245)) (lf 136905641205941) (lf 95668450738200))) (node (node (node (lf 4764803079) (lf 1080943082922508304) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 8855337980866691924032) (lf 11745452175) (lf 11745452175)) (node (lf 136354006221000) (lf 1098955282677825548) (lf 136354006221000) (lf 136354006221000)) (lf 2105583)) (node (node (lf 5301985295) (lf 9150666003643397701648) (lf 5301985295) (lf 5301985295)) (node (lf 16845856947) (lf 1004379691844468744) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 9002956954059747770404) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 10330573015638421438472) (lf 8855247889082935050268) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 57730333745223) (lf 14966997074) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135039063399416036) (lf 134155183489116) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260771)) (node (node (lf 532513) (lf 963882476215304236) (lf 532513) (lf 532513)) (node (lf 63228026216531) (lf 8707628889501600137224) (lf 63228026216531) (lf 63228026216531)) (lf 16712130775) (lf 105564055535660))) (node (node (node (lf 79791760533807327459983364) (lf 79170072051728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 8855355999663247949896) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 111060607123476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067521)) (node (node (lf 720655664502898824) (lf 117653515894808) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16980025501) (lf 14966423564) (lf 16980025501) (lf 16980025501)) (node (lf 6912794663) (lf 118758396592166) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 1286173) (lf 85767544750108) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 1004423676739420234) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 1099008059235991656) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277173)) (node (node (lf 3557072901) (lf 981902372551442476) (lf 3557072901) (lf 3557072901)) (node (lf 51132995624981) (lf 8117513223126915891208) (lf 51132995624981) (lf 51132995624981)) (lf 140754200477940) (lf 1080959579020197934)))) (node (node (node (node (lf 1138821) (lf 105564055699520) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8855337974269622157364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061571270) (lf 8117306059743079727116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298289549712696230074)) (node (node (lf 7453250302387237781643) (lf 864770298527350800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1387137825643986964) (lf 1135019264605585484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 139103053652125) (lf 7305676355290286866468) (lf 139103053652125) (lf 139103053652125)) (lf 3318163)) (node (node (lf 46732801187861) (lf 963880277192015896) (lf 46732801187861) (lf 46732801187861)) (node (lf 581699) (lf 1004393987374891044) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 8707836073776157229098) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 221207) (lf 1135006070465789996) (lf 221207) (lf 221207)) (node (lf 15906480331) (lf 8117197971152999383048) (lf 15906480331) (lf 15906480331)) (lf 68727329415253) (lf 89619861700624))) (node (node (node (lf 2483200005) (lf 131952334995540) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 9150666023434607001652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973385241) (lf 9396092940) (lf 5973385241) (lf 5973385241)) (lf 17249050861)) (node (node (lf 112709673787525) (lf 1080943082922950672) (lf 112709673787525) (lf 112709673787525)) (node (lf 135801968418983) (lf 1135043453861691470) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 129753378816036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 12282159251) (lf 1080981565829988376) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 1062972118746890278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016382146554406048989228) (lf 13556842570) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391835)) (node (node (lf 1826959) (lf 963875879145439276) (lf 1826959) (lf 1826959)) (node (lf 647185) (lf 8117306057544056471560) (lf 647185) (lf 647185)) (lf 1135043461982863540) (lf 131952334995480))) (node (node (node (lf 11208302727) (lf 6641530507245635469328) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1080969471202017344) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626206978131) (lf 7748371182666264117268) (lf 67626206978131) (lf 67626206978131)) (lf 2056431)) (node (node (lf 11745222795) (lf 864776894657298456) (lf 11745222795) (lf 11745222795)) (node (lf 102816351084699) (lf 12818907144) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 990882084955062308) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 3959644179) (lf 864776895999770652) (lf 3959644179) (lf 3959644179)) (node (lf 5973286921) (lf 1564776) (lf 5973286921) (lf 5973286921)) (node (lf 1135039063399366860) (lf 945864780378947654) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3228009)) (node (node (lf 105563922071696) (lf 1135019264605519916) (lf 105563922071696) (lf 105563922071696)) (node (lf 133605361377491) (lf 111059801817096) (lf 133605361377491) (lf 133605361377491)) (lf 16577781975) (lf 117658683621420))) (node (node (node (lf 900799099506311300) (lf 1134986279256424464) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 1080973869248528456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241869901) (lf 9932963860) (lf 6241869901) (lf 6241869901)) (lf 1056881)) (node (node (lf 5570453523) (lf 98961684070424) (lf 5570453523) (lf 5570453523)) (node (lf 138550948823196) (lf 1004421473555382284) (lf 138550948823196) (lf 138550948823196)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 10478164982626875818004) (lf 1134992876326469660) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128657491853515) (lf 1004423677276291154) (lf 128657491853515) (lf 128657491853515)) (lf 1990771) (lf 3449251)) (node (node (lf 125356406513826) (lf 1117012562409111596) (lf 125356406513826) (lf 125356406513826)) (node (lf 64327403610133) (lf 8117540244724680163336) (lf 64327403610133) (lf 64327403610133)) (lf 140754200461528) (lf 864790095440904244)))) (node (node (node (node (lf 1204359) (lf 1080976071694614604) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 8043699249423435006004) (lf 7046733833) (lf 7046733833)) (node (lf 9076798001593970114710) (lf 6272640659568023879692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227619420)) (node (node (lf 24740957921293) (lf 7527172381168909221904) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517816152213) (lf 9298140910026889052236) (lf 99517816152213) (lf 99517816152213)) (node (lf 1135028616763637916) (lf 8117333094534983532580) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3244301)) (node (node (lf 99516339626117) (lf 112155421147160) (lf 99516339626117) (lf 99516339626117)) (node (lf 13758963845) (lf 14966620196) (lf 13758963845) (lf 13758963845)) (node (lf 16846250187) (lf 118759201898546) (lf 16846250187) (lf 16846250187)) (lf 3342667)) (node (node (lf 1319063) (lf 100060793061420) (lf 1319063) (lf 1319063)) (node (lf 15906611405) (lf 6051198663690790535176) (lf 15906611405) (lf 15906611405)) (lf 68727329169461) (lf 918823943845543952))) (node (node (node (lf 1122437) (lf 1135039058432458864) (lf 1122437) (lf 1122437)) (node (lf 59926403915789) (lf 1080963973643927606) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901705) (lf 8707754992490189996044) (lf 8120901705) (lf 8120901705)) (lf 16980484317)) (node (node (lf 7526974222789667537028) (lf 981863889644453904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220161174) (lf 1080983764853276756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876131) (lf 891802893152731172) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 14429905047) (lf 1135043453861691416) (lf 14429905047) (lf 14429905047)) (node (lf 126458200129735) (lf 1004421475568648234) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104396091627) (lf 120960372670546) (lf 139104396091627) (lf 139104396091627)) (lf 3408225)) (node (node (lf 2214830097) (lf 1135012667535654956) (lf 2214830097) (lf 2214830097)) (node (lf 630801) (lf 91268592222216) (lf 630801) (lf 630801)) (lf 2023543) (lf 89620667285532))) (node (node (node (lf 11208417415) (lf 8043483056850111528976) (lf 11208417415) (lf 11208417415)) (node (lf 16174817455) (lf 981890277923520576) (lf 16174817455) (lf 16174817455)) (node (lf 121510733439179) (lf 91269397528596) (lf 121510733439179) (lf 121510733439179)) (lf 2023615)) (node (node (lf 1140957193) (lf 1134992876326060056) (lf 1140957193) (lf 1140957193)) (node (lf 12953542813) (lf 1004418174752014344) (lf 12953542813) (lf 12953542813)) (node (lf 1941733) (lf 1098968476817358884) (lf 1941733) (lf 1941733)) (lf 3522861)) (node (node (lf 12550643867) (lf 8043681221830785957916) (lf 12550643867) (lf 12550643867)) (node (lf 13490512009) (lf 1004413780866187334) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 9003074068540780544074) (lf 16175194347) (lf 16175194347)) (lf 3260781)) (node (node (lf 352291) (lf 131948912164908) (lf 352291) (lf 352291)) (node (lf 119861130453138) (lf 9127657480) (lf 119861130453138) (lf 119861130453138)) (lf 66528306077785) (lf 810743601377476654))) (node (node (node (lf 1138699) (lf 810727102998806544) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 1117002666804412488) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 8707773011286746021908) (lf 68725718605853) (lf 68725718605853)) (lf 17249050865)) (node (node (lf 14161191059) (lf 1135006070465789976) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 1099000914021089292) (lf 516151) (lf 516151)) (node (lf 8121032807) (lf 1062940778773151782) (lf 8121032807) (lf 8121032807)) (lf 3408193)) (node (node (lf 10537361557) (lf 1134992876326518812) (lf 10537361557) (lf 10537361557)) (node (lf 128657491845258) (lf 1062972122102333528) (lf 128657491845258) (lf 128657491845258)) (lf 7718199347) (lf 3219847)) (node (node (lf 1368103) (lf 1135043453861691436) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 8707854069482969071624) (lf 1761367) (lf 1761367)) (lf 8389615675) (lf 1116991671687995444)))) (node (node (node (node (lf 1335443) (lf 119857706909774) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 981883680853704756) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106603545) (lf 7969759128750899150860) (lf 48934106603545) (lf 48934106603545)) (lf 139105067245805)) (node (node (lf 80999653353768227677749252) (lf 918813494055895056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16443154597) (lf 131948912214094) (lf 16443154597) (lf 16443154597)) (node (lf 761945) (lf 7453286336677250744356) (lf 761945) (lf 761945)) (lf 3490065)) (node (node (lf 98966046916740) (lf 5637783576) (lf 98966046916740) (lf 98966046916740)) (node (lf 13691846788) (lf 1004421475165995044) (lf 13691846788) (lf 13691846788)) (node (lf 1941613) (lf 134152364916786) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 1269911) (lf 1135007169977434156) (lf 1269911) (lf 1269911)) (node (lf 1062970472097464460) (lf 8117233999950018412552) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 136905641320629) (lf 1080953530431176720))) (node (node (node (lf 11074183301) (lf 918813493921251344) (lf 11074183301) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 1080966172667183162) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136903762043081) (lf 8707836057283482812428) (lf 136903762043081) (lf 136903762043081)) (lf 974959)) (node (node (lf 918820095555379332) (lf 8855401004873196158992) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11585104751532957909018) (lf 1135039055815114836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 9002920925262728740900) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 10330320810210796666888) (lf 981870486713892892) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 126458200121478) (lf 1062972119552196658) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057823949) (lf 129756868477016) (lf 132507057823949) (lf 132507057823949)) (lf 3514795)) (node (node (lf 4362346521) (lf 1080973869248479276) (lf 4362346521) (lf 4362346521)) (node (lf 12396716463577138528272) (lf 93467615510536) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 8121147447) (lf 95668450738220))) (node (node (node (lf 1122313) (lf 819734300642869264) (lf 1122313) (lf 1122313)) (node (lf 16107700398) (lf 9150666030031676768320) (lf 16107700398) (lf 16107700398)) (node (lf 120410684874907) (lf 7453250299084138692628) (lf 120410684874907) (lf 120410684874907)) (lf 2105473)) (node (node (lf 88520417976457) (lf 109955994976280) (lf 88520417976457) (lf 88520417976457)) (node (lf 16980074653) (lf 1062972116733624328) (lf 16980074653) (lf 16980074653)) (node (lf 1876133) (lf 97867675353126) (lf 1876133) (lf 1876133)) (lf 3506479)) (node (node (lf 12550627467) (lf 7896125283639350624284) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1062972120894373958) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 990910672257384536) (lf 16040911023) (lf 16040911023)) (lf 3457393)) (node (node (lf 1400995) (lf 119852807913516) (lf 1400995) (lf 1400995)) (node (lf 51133264076883) (lf 891787499989942280) (lf 51133264076883) (lf 51133264076883)) (lf 13872528070710125199448) (lf 95668451000366))) (node (node (node (lf 9597722763) (lf 9150395787665754980368) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 9298239987019668127816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369933) (lf 8117540251321749930004) (lf 8389369933) (lf 8389369933)) (lf 17248952513)) (node (node (lf 14161240211) (lf 900825483422728216) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 14966489108) (lf 1564855) (lf 1564855)) (node (lf 8121032777) (lf 120957688315946) (lf 8121032777) (lf 8121032777)) (lf 3522881)) (node (node (lf 10805813397) (lf 918829986595848236) (lf 10805813397) (lf 10805813397)) (node (lf 5167996941) (lf 1099008066416705644) (lf 5167996941) (lf 5167996941)) (lf 16443662515) (lf 3506557)) (node (node (lf 88859811120685952352403462) (lf 95663149400110) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12618104419557713788950) (lf 9003074032256896827400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16980599019) (lf 100066497560630))))) (node (node (node (node (node (lf 90119) (lf 918836589504331834) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 900818886755680308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804250415255) (lf 7305649320498383061004) (lf 135804250415255) (lf 135804250415255)) (lf 16846250203)) (node (node (lf 11476885643) (lf 837748701165731856) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 1135019264605536332) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103053766861) (lf 8117315080136474017828) (lf 139103053766861) (lf 139103053766861)) (lf 3227907)) (node (node (lf 29139004497941) (lf 1116998268757737496) (lf 29139004497941) (lf 29139004497941)) (node (lf 1441222253865320480) (lf 1004423673115541524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 8707755008982864412714) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 8117288054694580748428) (lf 981883680853491756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315496973) (lf 7305541231908302716936) (lf 7315496973) (lf 7315496973)) (lf 16309182643) (lf 3539327))) (node (node (node (lf 2483101701) (lf 117658683621460) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 1080962874132299828) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526426882073) (lf 111060070252556) (lf 66526426882073) (lf 66526426882073)) (lf 141304224719085)) (node (node (lf 112709673787531) (lf 79170474983440) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544503578646) (lf 1135026961187029070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 942183) (lf 118758262374436) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 3691192343) (lf 117653516222488) (lf 3691192343) (lf 3691192343)) (node (lf 47833655336967) (lf 14966636582) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129722466349) (lf 129755660517446) (lf 62129722466349) (lf 62129722466349)) (lf 3359063)) (node (node (lf 1564823) (lf 918839882200645676) (lf 1564823) (lf 1564823)) (node (lf 5302231057) (lf 7305649318299359805448) (lf 5302231057) (lf 5302231057)) (lf 139104664461493) (lf 100066497314840))) (node (node (node (lf 4765048839) (lf 1116971880478343184) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 918839882737614912) (lf 16040452267) (lf 16040452267)) (node (lf 16644776136) (lf 6272631656766815633428) (lf 16644776136) (lf 16644776136)) (lf 2105567)) (node (node (lf 9731956875) (lf 9298239956233342550032) (lf 9731956875) (lf 9731956875)) (node (lf 12550758555) (lf 1004384089891045384) (lf 12550758555) (lf 12550758555)) (node (lf 7315726437) (lf 8117540260117842952228) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 1269787) (lf 9150395794262824747036) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 14497079384) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994218402152652) (lf 15838576744) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3309923)) (node (node (lf 10805813393) (lf 981896874993221676) (lf 10805813393) (lf 10805813393)) (node (lf 50033618214931) (lf 97865662087176) (lf 50033618214931) (lf 50033618214931)) (lf 16712130743) (lf 112161125400620))) (node (node (node (lf 110510650499207) (lf 79170474704912) (lf 110510650499207) (lf 110510650499207)) (node (lf 32439284441139) (lf 9150503904843137646664) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 115458653700116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034801)) (node (node (lf 1204243) (lf 131948911886360) (lf 1204243) (lf 1204243)) (node (lf 105565599989916) (lf 1004411577950584844) (lf 105565599989916) (lf 105565599989916)) (node (lf 16040911047) (lf 120957419880486) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 51129237069845) (lf 963856087936253980) (lf 51129237069845) (lf 51129237069845)) (node (lf 129207314784459) (lf 1062972121162809418) (lf 129207314784459) (lf 129207314784459)) (lf 16175194349) (lf 3252619)) (node (node (lf 6778429477) (lf 1080981565829988396) (lf 6778429477) (lf 6778429477)) (node (lf 64327135158293) (lf 945830695518486536) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284696) (lf 1116988376039227438)))) (node (node (node (node (lf 1204357) (lf 1080969474624847936) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 9150485879449511854132) (lf 2617548809) (lf 2617548809)) (node (lf 8191327264458147414166) (lf 738667311682322444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 1155085) (lf 864770298930003984) (lf 1155085) (lf 1155085)) (node (lf 12148170917) (lf 8855401037858544992332) (lf 12148170917) (lf 12148170917)) (node (lf 138553297944780) (lf 7453250307880231714852) (lf 138553297944780) (lf 138553297944780)) (lf 3326211)) (node (node (lf 83418980840614172431630340) (lf 1080973869248479256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 614467) (lf 1004396186398179364) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 8707854088174666743850) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 221199) (lf 864791188308672556) (lf 221199) (lf 221199)) (node (lf 13758980237) (lf 630578721601978376) (lf 13758980237) (lf 13758980237)) (lf 68727597867093) (lf 783715955024183312))) (node (node (node (lf 9463472261) (lf 136350381572180) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 9298276004821570879540) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865737) (lf 129751768203276) (lf 66526426865737) (lf 66526426865737)) (lf 17249050845)) (node (node (lf 112710479126669) (lf 1116971880478785552) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 981902372551442516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 134151425392676) (lf 1892581) (lf 1892581)) (lf 3440925)) (node (node (lf 14429642899) (lf 1117010363385823256) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 1099000915765919782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630434348) (lf 129755928952906) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3490139)) (node (node (lf 8191210140627507527822) (lf 981890277923356716) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7583948817) (lf 738665112659066888) (lf 7583948817) (lf 7583948817)) (lf 1117027414004498612) (lf 136350381572120))) (node (node (node (lf 13355786375) (lf 7526974222785304559632) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 1116998268757852224) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278171) (lf 8117306064141126238228) (lf 51133398278171) (lf 51133398278171)) (lf 2056415)) (node (node (lf 11745222791) (lf 981870486713761816) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109979) (lf 14966390792) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 8707854084876131860516) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 6107389979) (lf 8043645193033766928412) (lf 6107389979) (lf 6107389979)) (node (lf 7047028745) (lf 1826920) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 1062958370959196230) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 1335331) (lf 5637783596) (lf 1335331) (lf 1335331)) (node (lf 120410953375891) (lf 115457848393736) (lf 120410953375891) (lf 120410953375891)) (lf 16577781943) (lf 131952334995500))) (node (node (node (lf 109960357789828) (lf 7527055287578597376016) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619602099) (lf 1135017065582280776) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369947) (lf 129752305074196) (lf 8389369947) (lf 8389369947)) (lf 8657969217)) (node (node (lf 10134659219) (lf 963869282075574296) (lf 10134659219) (lf 10134659219)) (node (lf 138551351476380) (lf 1004423672578670604) (lf 138551351476380) (lf 138551351476380)) (node (lf 15503777959) (lf 8707755006783841157158) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 10478164982626875817996) (lf 981870486714220572) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119860459298954) (lf 1062972121699680338) (lf 119860459298954) (lf 119860459298954)) (lf 7852679251) (lf 3506553)) (node (node (lf 125355399856260) (lf 1135026961187029036) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045589) (lf 972852293282758664) (lf 64327672045589) (lf 64327672045589)) (lf 2056315) (lf 98966985883700)))) (node (node (node (node (lf 1335431) (lf 10939433038) (lf 1335431) (lf 1335431)) (node (lf 162734700544036) (lf 8855355988668131672116) (lf 162734700544036) (lf 162734700544036)) (node (lf 1777753) (lf 91268860657676) (lf 1777753) (lf 1777753)) (lf 14020102025499227553884)) (node (node (lf 42334217707533) (lf 900799095546380304) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 9150666036628746534988) (lf 134702322573477) (lf 134702322573477)) (node (lf 138553297830044) (lf 765702103586127908) (lf 138553297830044) (lf 138553297830044)) (lf 3293453)) (node (node (lf 810733704834072708) (lf 963882476215304216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15369576581) (lf 1004411579561197604) (lf 15369576581) (lf 15369576581)) (node (lf 16846250155) (lf 120958225186866) (lf 16846250155) (lf 16846250155)) (lf 3178833)) (node (node (lf 1319055) (lf 100061195714604) (lf 1319055) (lf 1319055)) (node (lf 14832738445) (lf 6567707497755597504520) (lf 14832738445) (lf 14832738445)) (lf 112434528969722038816768052) (lf 89619861979152))) (node (node (node (lf 10000375941) (lf 702640708586242064) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 8855301948771138011194) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973286937) (lf 909804097522712588) (lf 5973286937) (lf 5973286937)) (lf 9445872513900345131228)) (node (node (lf 918813498284261508) (lf 1080943082922999824) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974220062870) (lf 1117012562409111636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925351) (lf 8707755005684329529380) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 963870385950048390) (lf 810733698323677212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117661167575174) (lf 1062972119015325738) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057873101) (lf 14093713490) (lf 132507057873101) (lf 132507057873101)) (lf 3440993)) (node (node (lf 4362346525) (lf 918844280247222316) (lf 4362346525) (lf 4362346525)) (node (lf 925769) (lf 7748380183268449107976) (lf 925769) (lf 925769)) (lf 8121147507) (lf 89620667334684))) (node (node (node (lf 13355901063) (lf 8855139796094808195088) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 1080969471202066496) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139091) (lf 8117315071340380995604) (lf 138003542139091) (lf 138003542139091)) (lf 1958111)) (node (node (lf 10035172900632860393480) (lf 98959536521240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980123835) (lf 1004421473286946824) (lf 16980123835) (lf 16980123835)) (node (lf 15906676901) (lf 9003074047650059616292) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 14698127515) (lf 8855337961075482624028) (lf 14698127515) (lf 14698127515)) (node (lf 119310502125705) (lf 1004418178912763974) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194343) (lf 1062964968028962898) (lf 16175194343) (lf 16175194343)) (lf 3309933)) (node (node (lf 417827) (lf 136347495546924) (lf 417827) (lf 417827)) (node (lf 133055269986450) (lf 129751499767816) (lf 133055269986450) (lf 133055269986450)) (lf 13872528070710259515480) (lf 819750800632234030))) (node (node (node (lf 2885787659) (lf 810727103401459728) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 8855401035659521736776) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820749) (lf 945837292588253204) (lf 6241820749) (lf 6241820749)) (lf 17249050817)) (node (node (lf 12013723795) (lf 900819985864507416) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 1004392886789505044) (lf 516143) (lf 516143)) (node (lf 7584161893) (lf 108863060230186) (lf 7584161893) (lf 7584161893)) (lf 3440961)) (node (node (lf 10537361549) (lf 8043744272225569259548) (lf 10537361549) (lf 10537361549)) (node (lf 1679437) (lf 1099000919121363032) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 3375485)) (node (node (lf 3691372583) (lf 9150395804158429397038) (lf 3691372583) (lf 3691372583)) (node (lf 48934106587207) (lf 9003001974662858768392) (lf 48934106587207) (lf 48934106587207)) (lf 8255266907) (lf 837769597188259894)))) (node (node (node (node (lf 729663413244969092) (lf 131948912164899) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 90068884478223274941366282) (lf 1080962874132250676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401673) (lf 8117333081340843999244) (lf 5973401673) (lf 5973401673)) (lf 16980599029)) (node (node (lf 81000833945388945089052676) (lf 918813494458548240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443154581) (lf 136347495596110) (lf 16443154581) (lf 16443154581)) (node (lf 1056861) (lf 801730900605157412) (lf 1056861) (lf 1056861)) (lf 3277077)) (node (node (lf 810733704834072708) (lf 117653516173336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125358017413252) (lf 1004423674189283364) (lf 125358017413252) (lf 125358017413252)) (node (lf 62129722712109) (lf 1098976173398753330) (lf 62129722712109) (lf 62129722712109)) (lf 3277139)) (node (node (lf 1269903) (lf 864793387331960876) (lf 1269903) (lf 1269903)) (node (lf 5302214727) (lf 9002677715489687502856) (lf 5302214727) (lf 5302214727)) (lf 139104664576181) (lf 1116982327450206224))) (node (node (node (lf 1220741) (lf 79170071887888) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594852366) (lf 1116994970223018042) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14564376776) (lf 8707854071681992327180) (lf 14564376776) (lf 14564376776)) (lf 14093889000144529899582)) (node (node (lf 1171471) (lf 9150548910053085855760) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957843482) (lf 1135043453861691476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925283) (lf 8117513238520078680100) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 10330573015638421454868) (lf 1080949679992438812) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1646665) (lf 1099000916571226162) (lf 1646665) (lf 1646665)) (node (lf 139104396091597) (lf 134154915053656) (lf 139104396091597) (lf 139104396091597)) (lf 3539297)) (node (node (lf 270361) (lf 1117002666804314156) (lf 270361) (lf 270361)) (node (lf 1728595) (lf 7305676339897124077576) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 98966985670700))) (node (node (node (lf 1677795335) (lf 864770297587662864) (lf 1677795335) (lf 1677795335)) (node (lf 16107552912) (lf 9298239982621621616704) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675210) (lf 8117333085738890510356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067577)) (node (node (lf 9731940489) (lf 112155286667288) (lf 9731940489) (lf 9731940489)) (node (lf 12953493661) (lf 1099000913752653832) (lf 12953493661) (lf 12953493661)) (node (lf 7047274567) (lf 108862791794726) (lf 7047274567) (lf 7047274567)) (lf 3162419)) (node (node (lf 14698111115) (lf 8043699236229295472668) (lf 14698111115) (lf 14698111115)) (node (lf 50032947060747) (lf 1099000917913403462) (lf 50032947060747) (lf 50032947060747)) (node (lf 1080995317913796782) (lf 1062968266563846232) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3482023)) (node (node (lf 1466531) (lf 131948912214060) (lf 1466531) (lf 1466531)) (node (lf 64327403610195) (lf 8707754990291166740488) (lf 64327403610195) (lf 64327403610195)) (lf 136905775554777) (lf 95668451049518))) (node (node (node (lf 10403029131) (lf 9297969740255699828752) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 112155823816780) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241755165) (lf 990873288862040084) (lf 6241755165) (lf 6241755165)) (lf 1157563659344281792)) (node (node (lf 14161436819) (lf 918839882200645656) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 1004411578487455764) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820872) (lf 11409358890) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567)) (node (node (lf 10805813389) (lf 1116988373152940076) (lf 10805813389) (lf 10805813389)) (node (lf 51132458688525) (lf 5460866824533992112136) (lf 51132458688525) (lf 51132458688525)) (lf 16577880275) (lf 3539325)) (node (node (lf 100617059360903) (lf 1080959575597416494) (lf 100617059360903) (lf 100617059360903)) (node (lf 12618104419557713690646) (lf 6051198665889813790732) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16980599003) (lf 963870386754863158))))))
set_option maxRecDepth 524288 in
private def p23592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38e623d8dc09c6f07640198e0f095e07ba71ac1b71c6705240b64e3182be031c0d746b58cd210ac23d8e2703721cfc0b686ff0d6937060e28dc09c5f053c2fc83c108a138b601a83209c57155c2aa84c29c531cdc3b5c76d0ed5389e0dc847b09453896026803100d52fae26e8bea9c43161c7104e238936173419884129c4303fc1eb48b99256018445c4dab8cea36ac70584c29b8319c42518dc1060d387e28c84c29b3700ec6cd4e1d809a01aa368c6f10da1386e1c583229c3301041914e179c16383a70ac01500d5384e1f083591639384624d84409c1f01341054e0d8932126c1e94e0b89da13a432d426d83ae09b2704c0f507ad36ae33a8daa9c0f135c0f746918e621a42702c03100dd380e15b813100dd380606082409bff1464045822a9bfb197c2c8861483fb37d4110404383a6010c0fe4dfb8aba156c261422183aa01dc1104df9985204ec6004df78a0a075403b8ddf044237d66c786929be72ef462d813b19f537c632586410bd537be17d85790afa0b426bfc30f0a0e35fc6f6c1d500f608820f9c1d903e507c626e804103e137ae075802d05160f9c6cc876f8ede043a350c7310d4107ae01c81ea83e700e40f94de989a618c42d54de78c6616b2351c6f10d452fde26b856a97d701040f74be597ca0fbc1f28bea97cb2f941f38bf69bcb12dc25c860c9ae313bc6b84de3821a05b26f0c42b0945375e3318d66860b199418242a183b20a846eb4ddf80ee1a0a6eec5fd0ce6196a6edc49b0679376603d821e9baf00f40f84dd581fe0f6a153c2f5054d359e1788d668413076c02c824b0411374e041836e9ba3055c0a9836e9b9f126c2a6801f02a206ba6e6c3bb0756227236bc6f303571e0c36b4199833206ac0724dcb8e6a1ab63bd86ac8bfb17f46e4c5fb098502f6288855e817302e400680bc9b8f076c1044dc581060dc26b8c1db1ae1370e04183729b831bec39dc73d0e7536fe01c81ee9b730bd46b34db18bf2053c15e4dad85f618246d5c5550cb536a624c82fb0c16196a6d1c58701fe09f26d0c5770986170c2d74d81895a36ac298432f89ca011c19744ab895634ea6bec0df00d534ce01b8181022d17b6300865a8bd317b432185e88d9b19d431b44ab89561b345e8471f8ea61b02366c4dd042a329a344c611071214c2341c023070e035405044ab89b234fc3448d810ae2345426e84d5194e34f46d084ab1a56020c614802b1b521afc34186cd0e3e368a255c68909aa34f426e8ca71b42136469f8d810ade34cc25584a900ea006426284b307b211241bd856306ca35f42964d819b02135469e4d819b0236b26cfc505046636926c0c689098a07446d08d81061e140c6cf83551a460dec2b184df0a5a36be2568dab8e9e1dcc3a04d9f8a060dec6cf4d8189b21a246d08d3f098a34ac0418c2900560844672871f0d9a1a0c35f8da91b760a1c68a471f8d1234ac0458cfb0a0a36840e88075002612d4257821f04760822344cdaf09b234fc6d884b509ba329c6dc8035003e36fc6d58c69005a135469e81d1098a12c42578d81041233ec11d8505046207a435f86c30d061a243668765043e36f403d8d391a560e2c38f4dbf8ade15c469980ff1a2936f630883ef0b311c7e38f83729b5713746538db1096a12bc5a38b490422339410482491b5536ee0e8802b046a07a26dcc4b505160a1c6348d15006203cc00f4db7805e037c05b4db58a0a08cc2964db38ac634f23a9c7670ea536c60268daf9b5e339206ec17f01ba02ca6d7c4dd0422329a6d6c4dd194d36ae25a8031003e03bc071806a9b4708446724d81896a12bc1088da28e3f1c7c1f783e71a721154699471f8e3e1d946c085990c2234e26d4cd3b03a2131425a84b3095e2d1c5a48d9903d231a410a8211050600fc0798bd119ca09fc13e804d05560824161801f019a06bc0be81169b4f174409a82b49b4b158c2964da399ca090c1044d9f89aa34f426e8ca71b4234ec26284af00ea0c3c2b18d9f0a5a35f41b14da1846208d467d80811851367e009839f0672348a6cec4b31b370e5c191411187ce03ac0884d9989a20a2c0f44d978ba204d42084d818892115469983110ade03ac1e5476f8d861a7e3ad869e8e1b1c343b986928a6704a42dd81430bb614be354873d0edd04862ff846282370484007811a80e70204059407180e6002c038400386f6000a252c533094a14ba6b6c51901160dc2077c0f101de06ba36fc6df0ee61d8a002c1df053235b2001c00500063602384c7310e113656121825e9b271dcc38647018d061c026c8c5050a06323a6c7c7730d99363600c811e9b171c0c3874d8383b2360a6c4c6890e3d000600280011b0f137c196474b872a0c8a342c6850e9536160ec80211b070a6c0f547038d0a1c0a6c0c50306c535fe1b186cf8d1a1b3a6bec70d0ee61d3a364c7750d9135ee26c83228e2707640f5468d8d1a1c4a0f7c1d903dd35e626e8c0e9aef07640f9469b8ebe1a6a2a6c12f0266007a2a4c54d096215226bac131025a007a6b9c5ff02ae118a6b8c05904150c1e17883068b67025406b45ad8b6612cc2d6424d83b609341124d6f885a10ac20c892e9adb03cc2be827c9523246c2118a909ad7014402a81ae9ad300ec6b44b7f9ad62dfc011802717fd2dfe6b58b9500562dfa6b5c025005200b45c04d69871e0c8a6b3c1c50609) (q (ReplayFast.packedGroup 6 0x307411a8d0c831f123429f86751c2e262c5008257015e27dc376821b183e08d468740c1928e286443e8db90372030450283030df61a7435985f1031d03060dc8a2d03f219d404882d704aa262c50089f7012a0524060821b02de1aac35881ab0d3608f410780d69433251c6dc8a2d04b238c2229c14f08a507e60fc8a2f1c8e38c2228c0bf047e154c51041f9945a28bc72d887d04aa07e416a8e47131627dc500821b076a28640e184510dda33f239cc04d1b8d1bb611382251bfe14dc054839c88a317d43318489145628a40a782bf0dda1b9c39d86f10eee128c22883df0c2907e6516898b1cb621f44a38a2f090209544fb80c10386198c2f881b50d361ce40fc84a29cbb135418d4e5b84b228b272cc4d703d9395e0ab84649cab067c0724e4d829611d42f984529c6328140fc8dc09bd70584305846491e704240b641f983f223ca6ecc1b71b0f19bc18345f180c223ca048c0911bd628646ec853f1b0e17c41718e1784b6380e2ac856a9bb302442f882e304c6361e04885f105c628144c58deb143212340e28671060e1bcc0d582dd1402071c0578a2d0a7e0e746ff81f104ae27dc10d8d87093a324c7018a0f9bb2283a701c35901ca15ac05f854f047d28b651683ab1441380634e86fa9bd702442f882e3140a262c16e8a011bee086c4fb8deb076a21f26f5c2571bd537de0e28671060e1bd43698237070e08e26f5c3b3145937860198d769bbf1cec36e4dd9875228826dec14902dd36e623d8a289b0f0e746ff81f11929331e04180ba8ec328641d28a208d531bf43b046a58d5a1a922c6c103030d138e35486fa812f154c120409191e6138c0f885f1012228bc4798097037e391c2c645f183e2361a2c6c6630be2105c2518a290e6a163472647f58946185c3f9c75b0e690246479809109c7138c50246d5815e061a271ca2f1c8e19940de83070df61cec71e81f9885a28a2048c1f1012105362928c6e8123361c51788f3012e391c04840938092012c0d74091882e0b5450085f513161fd43f986d510fa06ec030866309461ccc39a873903561b9c3ad869b0f06185c2928521145a09544fb80c1043608fc11e80d7057e138c0fc809101260534345c68b0d751b5612c86d50cc228b204bc8f3145e391c0df866305aa28042fa898b0daa21f4514842d198e128c0c287330e6a302c373875b012e185c50c823309120afc0a78a2a8dab17d4129825913ee28b410d85250472185c36a877e9b5706443a2418f931602540da818f02dd366601780b3002601aa6c3c8f3128e046c5148109189135fe0fb8c848f0f00cc389473f8cc6120425146ef8dde1cfa3c2c0ff0b0e09fa08fc00b002a047a3c1c615099a185a3c0c1db1b55093e17f824e8ef70bf4701477983b6385a299c4270a651dd63348de08d1313346de45b3899a1a220dac1b50b651dce24c8e308edb08cc6fb476780f635fa3b2c2f71c010c1617883048ebf07446f5473d8a0e3762398c2331bbd1cbe1868d868dff00b46cc432b8ce236e206ec02f01b908fe17b823e843f075410f42f5861a0caa154c2f50551090617b8240847b0bdc11e4363861e0d8a152c2f5054907a60e881e886070bc418143c986220f22196c30d06591ade37f86b68dfb1bfc37e46ef8dfe1bba36ac6ff0da9064639e81908d671cf435946f18e7a1cba34ec73d0d391aa639e86a880131bc400446c78de21b1a34cc6f10d311a2e398868a8d2f1cc434b47218e621c823aec75f0eb91b6e3af86da8e4b1db439246e18eda1b82395c76d0e551d6e3bd87788e5b1dec39646e98ef61ba2369c77b0da51d0e3c187428d1f1e0c34747278f061c9a373c7830dcd1b8e3c186e28e8f1d6c3b2471b8ece1c6a388c7670e211a563b386948e331dd438c46bd8ee61af2340c7730d011c763b9871c8c7f1e1c31f47458f0a18fa3a1c7810c7d12b63a284ac8e831d0c25646bd8e8212b235dc7470959064635d81908d6f1af40c8468f8d6e0642004c68f00111a2e34580088d0f1a1c00446818d020022729c03f06450af617982bc857f0bcc15f4361861e0d821b2c30f06c90f2e18883ca9c7f126471f4e3d838a38f2090c4990241383e0ed8e0e9c3f077470f41eb83b207aa728c6711acd37b62838dec9bab161c6ea4dbb899e36ea6d8c2f31b610cbe186832e9b3b00ec6ce4d73891635ca128c2ff04a107b60ec81ec844b0774112422983ba08a2113c1dd044d117e24c845e85670bf415942b785fa0ada15cc2fd05710b4617d82d08417076c105420783b6081a106c1db041908ae0ee822a849b0214126427983be09e213ec1df04f908160ed8204882b126c20a44138936104a208c49b08210ac617e82b0856b0bf415a428183be0a0213dc1df04f509fe0ef827e845b0774116440d89361032207c49b081d119e24c846688c71264231446189321182232c49908c937fe0ee8dfe8543136c15041f183b207c26cbc49b1b2d368e0ef8da29b4f0bf46d34e4f807e35ea726c77b0ef21852725c1830235392609f87370d4f1db43534e4788f228a2104c4ef04111ae635c81909c8b11e46e046cb8eda1b2a372c06117491b7e3b686e484db1b7c1364e4389da17923a5c4d50e95390629a853b098538fe0af8120849f196c12781ae819f0164277833c819b033c066801e9c7b19c42514dcd8766373271dce2b0ad5) (ReplayFast.packedGroup 6 0x141411982208ebf085460245298426300a1afc35f17260854609435f86be335c10a8bfc86bf2f641a3c387069e298a087c38106c5017e25984b1095e0084007800d001631b41a38d4901d61314010856f00be357c6648c3b17de074411a828b0a521bfc1e586c50d86112435087470222166434481650c1e12546ae405f81d612c426284af00420034005805f19a62fe462181d105160d7c39186a30d8e043c08886ff01362f821afc56f01d60084006800b07920f2c1fa844906760dcc6a78d53008a01e4221405f8ade03ac25884c5095e2f746bc8b8f0516017c221852907920f2c1fa844906760dcc6198c3706be1d7a294c28b03a21c8c38e86a30d8e1d8c08786ff0b3214a45f0c06314c5017e075804518660cec1fa83c90e461a8c02f810e88870a2c0e8856f01d60c4434080090ec61c8c2214bdd99561dbe2b780eb03a208d414586ff0d7e1b0c38e874708870f242cb83f50ba6110a3afc34314c50d1e20b83bf068e0cec1fa8d9717ba1dbc5fc875f1ac92f766228b8f0ebf04ec3af476f81d61dbc09d8bfb18e62eba3b7c0eb0ebe33545ee876f1b752f76141828504fa347a3afc0eb0ade0f2439186a3021e0a0c144828b04fa327a1a3c347186632d46a78d5117ba08d409d875e868f03ac1fb8be1068e2fe45fd8baf171e31ce2b781d1046a0f2439086fe97c3298c485813b17f22e3c1c08371121631cc09d8be09d2317447484f13803202ea56dcadb16253c460db8c1c8e8b3b7c3a24f0f89a616c23b8c50d0a951bf637e87708eab1d1c3aa4f0d8dfa0c1a785c66b060d3c2607a81189e0f12c476ac4bd0b512b6e56d8ed49dff14142964af1802602da05ac00f003202d256dceff15e22c9410780df15b53c1625984bd0a953bfe1088b248b6714142d9436588960d9276dc71f0a59000e0228002964b3b6c59283990cb219242b58efe9b170d6c1904003873e0cb2000c39f0006362c0004b25964a3a840cc8ed49e07362c1b14f0180160c8277fc2ff05f2097277ec57b07ad3bee38486ba9df312dc2a54ed9844e3b641124ef789a616a425e85429deb12bc25b85469de714bc09f4ef18a1a3712777c4bd0b553bb6005801502393bae31885b09dd301dc0504ee785f60bfc28c808b04593b6e59282fd05fe3b6c25782069d1b0dec2964a918a0a1af248bca911d1a245a772c50706c53b8e007832295230fd42108a909dc3002c1914edb9db62c9276ec4c905123b72383cd890e0d22fe45f8423108d3b7e06281909dbb15c476747218e421b1276dc2fd05fe0c8c00582049db312dc009820c9daf13541914ed585fe0be412d4ed38d7e1b143608d930d2e1d4c1b180a1075e14b2768c07b0a0e0d92767c5d507da165a766c4d91b353b2e1cc83229d9315ec2d44ec781fe161c1404ec58a1a150a761c035063d3b0601d83229d7f1a540504ebd87320c7a75dc4db03dd3ae617d82ff10f93ade2be827a9d6b01dc05146958d2a1b02759c2fb05f20ba2758c08104493abe26a839506353ab626c8e2c81db15d407683c89d5703d408e4ea989b23a9e1ac8e2c9d4b192432a85e49d47136c6bb4ea185fa0bfc74bc04d040922662138e968dc71b8c379489791320eec1d58896913322641d68a6c9d3f0f4420a45818b0a160230bc5f50c2d3a760b0860b08c5185633186149c03031c064801e836b06d470083069d3705242fa82bc9d33086c4a34e97825216ec1fe48e187562382138cd75003e09c415a4e9597ae04ec6374e8b824e16f4154492f9d1624ac2148910883f107c497493d927a27bc2388940927b11bc240893c883f10dc20f4e938a4a186a748c1350829235623788d494f306fc0a1492f925e29e421c890c925f10842118910883f10d420f892e9d1f16ec2eb4e8d88722a4207cc0fd01f206ba53ac437085a29d2745c4350856242a744c47d08fe11dc4ba48af876a0e944574e8785f605540d7436782ae0d9c2324e8588f210b46e0466d8cda14942f9846f0c2d231674288c5075a2aa2742c3bb075622ba2f8c21b0be10a5614a8a049d0705f40774e81807e047273ece7d060d39fe0e2821b0bf2053c18182bf1cfb1ba437a4e7b810239e62878228847f1b5c11f4e77874a0ed41d888969ceb052c2398de29ce700bc0594e6d9cda056c13c4e6d9b4639b413d41f3896607ca738c517045539be08381b302d939b62c284628fe711e40df87f29cd704d420947f3885a185625187f30c2939a61b4815f08c905ae352816a9ccf00dc0594e3d885a38f2732c0ef0239398e0188093003d3986049806a9cbf1fcc2514e5b806a0c72723c6a70dee0c1a718c53f0ad5385e6b8835a9c1300c408e4db989b607b2060c229044a14640604c1d860e05bc0a9c6b30df505460a88153003d28be0938142945b15ec7044a2b835e0aac1284a2989b216ba510c6990eb128662e4865a8b03160432d4a0f8aa608fa502c03d1aed280634686ba93ef1a0435f81e8931719441284947829217d415f487d8a1e089a3b0c4d906411bb618386170d631d6c37a46ab84360afa34dc03b0639114618384e3028507e66ba82b6831f16fc09583fe818305842324091945a07e433a80910ec2030417182dd031e28140e283030de606ac246853f0cea127470b898b1402095c0e380af13ee1bb410d845101ca08f41ac8a0e8be3053c2fc82be847b))) (q (ReplayFast.packedGroup 6 0x2e8c5b083e31586023c0d686470936066c32984990bc610fc1a9835916aa2b4c07280d5114e210445a88b3074604a42fb844f07f218fa14ac49b1b5611045b140659e4e2e8c5b08b690ade2d3c26483e306220f1c01f808f0c9e191c1c282950d761c24348806509aa18dc5b3839d0c222a32032cac3011e06b424d819b09320c84753833f06a62b4c0728b5500460354459804506920fec1fc83a300ca22d4227844d0c7d0a560e881d710262c6459d829507390f1e24d84e109be2ca40678b5486530f1c1948680956f085456f4aaf809a01ba549c44b08422aba48fc49b165e033c5af46b788962ada1d0c0f304fd0d8604f8b6506c2347c5d18b6d169e195c323849b09322de41c0856b0ac62a4c54783c115150d865bd8b4f011e0e745d18b6d16ca023c0d6819b007e1354190836116e63a9c1a980e51e310d861ef8360852b135c14a409f813e3c8a150c50f0a89027e7278ba9011e2d3c1ce83a11e4e027c5b98b6d06c22dcc5a7849b085a106435b82a116b51ade24d839f123d0d8624d83610d6e2d6a1b0c49b0543033c6af8b2b04262b6204fcba9013e12745b5409f9c9e023c24c844b1b120f7404f80d515ae357c5ac839f08f20eec553853f1549027e03c8e4f06ee023c0d6819b1e4a03946af82a116b22c741cf802b06c211ec38a8699013d362622581ad0336126454d849d073e0eb45ac8d8911693c9e5b18dab893a2d921d0c08f1c9e0e7426c803f06422ea40d6849b03363aa41a980e51e5a2b0c5b08b6515a62d5479380d5089e113423588a71166127c25083a107460fe41fd8daa9e5b023c0d6819b1d52039426c803f06420d4c5d48f2d16da3c6656c8f1916b53cb604781ad03363aa407284d9007e0c841a98ba91e4e112c56a8b5701aa0e7c23588a69e4f023c0d6819b1d52039424c8f271e572a6c794c3ad11693c9e04781ad03363aa40728f250c62126423c83ad154d3c9624c84790c62230a791cba9011e06b40cd81a309322c1c58081871606112c791896f07ba2c147548ac701ca035442a4f2396022c1c5d48b030896023c327849908f612542408ab90c620e72790c4cb005607a214cc57d01e60a6413f463f837e18fa53bc3ab14ed3c761fb839f1e393c7e21c849b08462aca78ec49b1e3710b454c4f1981aa0e7c45488a68d6f0fdc1cf8a988c7f1adc1d0849f0c7d139602384e506593c5e55083ab15793b2e01d84d51d953c5670684b306453be624d8359087d376e24d849907aa383400a84b91bb51a1e3438ed38e22043a454c49b093222a41e088aa97bb191c3298bdc9d9f08cc75a4e8d825206fc21186631cab39242514e29896208aa6eac499072e36960c284909b1303946afc49b1abd35e62578ef89acf0eac55a4d658732393a6afc04f06aa0cda6aec08f0336068c24c810302d2061c22583e512dd35461ca8d1f89aa394a66bc00f07a916ce11985b299ab126c24c836f06da006425e83da999312644ba84711571327e24c8c73811614641ba4c518afa09fa622c38b180530ee3198492986f183c2494c13802602ca5cac60f1729300e24c836f06da003425883229233300c1d283ab1231300e48a83b312412ffe48e83ab12512ff616082e897f7126c24c8dd4926303cc08e46ff8dfe11c4240893097e315f42d84a0f818a283a5f0c49b17c2247a11fc0c50aa608fa5f7c8cf0ad52fb63378d6697c30eac4964ba3893612645d14bdd8bca38425d4c57b1c192e8e07a83d4972f18d45cac18309252e460198e06971b174c7084b8989ae235614d8a04919f126445fc50d06d91dbe02783368c37198c30d474792ea1c8e237896e8ddb19942f986ec8e3b11e42c787751c52175a37fc8d5119d1b4633c85ea8bdb19d42f646c383263952351c439117d0d9603c837f06c91a8611a86fe8d3f1a7c143828917291a7e5cb828b17451a2603c85031da51486328856a89eb36bc2244495877e11a424a44ad8bfe117a24ac45f08960dfc54444438a1e152a1afc50f0a8d0c662868370862f08a425b8dc6804300ec01a8041007e136426a8319062e00841af83e708862f62224c3871b49110e1af83e7195e0d7c1f383f5842a35221e5c079070202821afc35f18d90f2622383270cf2196a1afcb99042a31221a3c48f092e055c2334327888e171421f405f8a06158c746402180be00845cc8327042a2ffa193c347042a3142088c2c104fd043e03c8503021d008625984b1098a12bc010800f001a002c075835f0ade2f742218bb117020c9c391871d0d461b443b1811105060a245d1827f05760b045c98ba082232ec42b781110b321a240b2860f092e2eb2193c31107920f2c1fa844906760dcc5d38ba909be01e4281838114c6204c193868a888715bc075831103a20a2c2218b9109ea0f241e583f508920cec1b98b871712137c281844b095a2e343a3869f0b3204443078165092913d614581d10e46362438e86c70ec61bfc2cc859709ea14842564443851607442b784430e461c7435186c70ec6044437f859709fa026c53144438d4215bc07583c907960fd4224833b06e62f7c5f183f700f22fc4221832706fa298a350c28b0ade03ac3b78dbb0d7e1b14361871d0d421d1c1e581110b323b3c344844902ca183c24a8bec97bb2f743af434989be0d24022832c8007137c1a4800297bb08541a38cac9727) (q (ReplayFast.packedGroup 6 0x2b1c55b8d9b188a008c5d483d5001e0c8c3a588ef06ee0394226821515c62c645618b20889b040c5bf8ac9158a2b4c56f8add03a2132c11a86890d41008e0818b7f188a11345648ad5158a0f9c56f83fb072a2b7411a8022889b31140d6819b042a2b8c58c8b1b01ca113255bcab715ae0f9458d821515a92b6656c8b7b07ce2db256cc3ef07ca2dc255bcba915ae0fbc55b8b2295af2c7c10a8ad895a32b445d483eb16f60fb45b943eb87de0fac5bb4ad195a20fac1f28b6a95a32db41f08b72958f2b1c565c29d03e12b1e0208321103e0c945ee835a958703541cf856311592a9e3188544952708d402f4a918302399a502cf1f125500ce01981ee93b313646c548ef8cae191c2b548b389c2137c40f48a98bca110240fc49b1682033c59345b38732152201ec575007a00042d98d6515c51c2604082288d8f134c77546b78302046a341ca9b08f22a9a31fc421087223ba2d9c57500022d3c108821515ca2c9c56780df1c4915d601e8001169e2b8457b8211042a2be4563852d809a00bc6be44f589aa00ec75e44e58932020c1ba438189320e3c6e9429983aa131c548403d807a2bf214ace47027d027e5b3844b16dd00e601c8eba80031264000809f052a14341ba800d07020a62247c019001a04621e2c3ad13b10e065c48b148533381c57b42958002311414c8381160a027c57b8001193e2bec5a88b07052a2c2c2d9875709ba3a9c34b8731158d0a565a78b5105320e04582808f0cae06b4323819b17522c0c754856b158e03942b180d505290e060008c4505321274583429996a2027c000803d188a2c7c14c849d16390a665a78c9f161e141411984c708921d5c34b87310701027e0008b4f0c7e1adc04f8b09078a0a645d18b6e878b126c27084df0e110a6614c821515b90a6624c81d10996327c34183c5053214041b68375003200341bb802b04222cb471280d30a5a3ba21e2c077193e1a0c01584990d261afc790821504220a0c56e8b2d006238940698ee9013a0ddc0b28d8d06dd0a661888d8f0d7a08842ba856f05762cf414c8b7c813f1adc0008c9f0c7e1a0c5a784cb03a21414247809f09ca2c0c5a786570c8e15ac1e244e5891e000464f863f0d062d3c04786570c8e066c0d18cd507162c1c0c385630ad6139449f43c58622126c24c856309ea279c1e289ea891f1adc000863f091e12641b78019001a327c3418b4f070e1414265881f0d8e1b0240fc5050056132c6dd828308921d5c34b8eb502ca045a247c6b70a0a000464f863f0d0600ac5a784cb06ee123c0b28eb50d321d64224448f800218fc24786b68d8f1d4c224448f86ee141403b8c9f0d0600ac5a784cb091e207c454448f8a0a327c34184cb0892141403b864f0352191c329874f0eb2363c3638b93043e36ec10a82bb0476084414182ed0c6e2c9c5678299009a123a35bc6b7000122a66dd88138506046a35bcc9f16611a0e11a822f166d18fe000858b871a233a296c6970d8a3c84141811c89cb126423889ea87033be45644295893612644094065873e1392000c6b700ca0a542c5863f16a22d0c1c0850300f20c3c0008b4f098e2e8c40f86831b76084414188a90a5a247c4598b44923f131c48f805f11830e7c45ec74f1b26043a459c1d10ade22ca296c3810a06131c279852d0eae1a5c1e580d3115522ce2638499172a3602454c21503a2131c5d1849b09322b5456f8acb0ade033c568818309be124c3078d808d070a542c5863f11522d0c0008b51169e131c02f868300461d3c6c9810f073e357c58b46b780ca1adc14a481f89321b143608697103d22ae0188e15023922a601e8294903f1d4c051853102ca30da409c8b711820f0445e468380f2131c02f8a210d05008e2638ad300be1d3c3ab8d930d2e043c1d683ca800300ac0008beb16310006015802316a22d3c6c2800115911c265ae80cf165918fe2c5863f16a11ade0c18499187518fe14a82350c7e00f458c463f846a18fa348c4dd140900f601e8d828c7f162c14a8ba3169e195c323856b0c7e2d3c24d8beb162e033c6af8b0d04262b2231fc5630a060c3c263849b0932137c1cf810f1546207c552868d0d760f142fbcbeb163500066af8b17068200022c5c29500ca12645cb448f856a0812227c50f04550d8619f843e852b0194580836105290fee24c8633091d0f1e21084fe86c30c3c5a7809f0cae191c24d849906fa0e7c1a08361072a2c242b584c70a06158c0878a6d103e2a94551870f1b261a3418986850e9e1aec54e84ff0a5615b41e2858b0ba6183c70685a918f50d8624d8a8114c20d845638359160a106453f4361811e06b40cd805d01aa039444e4295969e2bfc24d80cf15f2357c14a406580ca2bf214ac213158d027e24d84e109be2be40678afe80cb027c04781ad033612641b08ba300ca0a541e3849506a60d6407283fb16ae2b541cf80d5114e11ac45543fb813e0d840328295078e12541fd83e3089d125624d843e889f023c0d6819b06a60d645af80e515be11361cf80d511510fee04f836100ca112c14a83c7011e193c0d6819b0932125454d839d09aa3a9c0728f28878f2e8c32386530bc612741e343f995aa357c5ab43c789322ddc5b583e30d6d0a561b0809f00ca2e8c5c6849b09320a545bb8b7107ba2a4a14ac08f169e17545b583e31b110196032829516d2) (ReplayFast.packedGroup 6 0x399e0ed81df0565397e2898708986f06cc25187370e6a1a9c3568c37027d18ee31d84a293c314242a3443b8cb2195c077811888630584175442f885e26fc474843113c110be217843b086626ea217c8dd085e238a71ec1bd1c79392608585931b1138f608382949c4f00dc08c4e2583be161c2614e19885631ec4714e138f46130a0bcc1790175383613982b49bfb10b40df81091c92389a465c93711ae18e6471810d119517762a684128bb3177431c85d89bab121c23243f38b2a04341f94dd390ca0ea4430463b8e6e1cd43b5875b0bae18ec6fe4d65882635942064901810a08a2374c59501211ae637486b891ff24041d288fe9b57397c30b49b7936e0ec41d489c0936f26e41d289b69b1b06fc38e858f0c761fca0a2c1090289362e39986e71d3121c61d288708d4b1a9409e4d899de6175a4fdc3ad076a27ea6c2c019002a03426c1c26f1b4d251609a82b88c37397c30d43fd82560ff249dcd83127625126c1c1070212289a49dc10b12e124de6c1893b126d360e08381091309360632286510bc92e261dd83ab10c925ce216897282e305c45c44d7d85ae0b8413f4aa5820e2a926b9c66308f2128a6b2c12f07b13576232845f02b60f5a554caa9074a2a5a0b5c10702d5335e2718ac687ff16ec1ff416b836605ac09f42a98dbe0aa266ac4231561331e0778136859b0b340d74c7b885a10e44f04c45837a041c7238140979303ec0d74b9f82c205641ec452f828614bc2eb4a7b826a0ada34fc43913d1062e07d8a7a83131cb437a417183c21a7c5cf8285179105160b8818902e505060a2818b028130ee0a486b4986f06340b64ad980b22b62560c93308462b0260eca1f075a21ea609c2c105d52fbe0c282ee97c319ac2284bdd80aa082a088c293022111460de845097670e5c05d4b5180fe2d425cbc9d105aa01ca5cac4870c6d2dce2408dc094b32dcc499842d1575241e483842d14b12e4e0b082d0971b01646e34a4d875229325c4c69f17651b8e33581bd0dc522b645683a511412dee1d68a4c96f30c1c37e85da96e710e4215892885db05840ab82ec94f70b0c13f4a75886e10e453d492f94ea24ba5b6c22916cb0034009806e96b7002c6094b55884223924f4c8e9084627a25a8c17701652cee01b8b3a968b01fc0bb80ba8dc73a2c371830696830b1c1154b3d821604fa59dc181022e2cde00c80b29277042c49d4b318b7a176a597c3ad13a90e461c88dc4965b0eac4d44b2b810202da594c0f704f92c9e02783388d13004c11441c186f61a220dac1c103692bfe2e48afe9527133c549471d8cbe1c72224c4c708912c863308e928fe7198c3f947799d421de2562c1b9158905be238816e963f037c7394aa789a62a9a074c28901d117b617d85ec8d430744350405f898e017a58bc2f71dbd29d621c8a74843f08cc10f4b118b923a7a1b3c48906cd2c3e0db83048e7b075439e4b0d893235ca584c2e9160f0bbc582c15505a12c0e01d838f198d087e03b8505043d2c0622a837295ff13042a6801f0666104a57ec46b1c792b862e88e6a8e3b10ac38e489795c2225a57dc15708c50f3630183cc95f3015c19b4aef833a06540c343cd82ae0f34244846295c714441ba4ae187720edc1d488ac95bb12241ec4ad989ce0ce2029c053035d2b5e1d883b90752227256ac11d030d2b4e0e380c9035d2b46592821116992b262c0827e958f06f409f4ac588e2128a3d5c7ab098520c62118830954b234c0858972951f06e43388c1c950315f42d449d1810208aa4bbc6450c9a18da4b3c6730bc505be0a5816e92bb06e40b6416f837205ba467c1b71b7922f61bd839f1505207e1ea84b31dc50e2626e8e1886ff0d64226432985160a2458840a38936126466b8f14807b207c186819b0346126445e8ba9154a00f45768b6b000200a4081802312ce061c5b9816912ee25741bf8b63193e0dbc4678b3500ea2dd40ea82330712028c4af895906521a4a1bfc44b06fe257a4bbc00116e605a432b86471aba25945b1838d0ad60eac4b849678cae191c62283fb072a2d8c4b38b74807b2a945d4881f0cae191c24e803d15d62db40008c4507f60e540118b6116de259e2b5839f0ac62a7201ec49d103e2a941fb89670206000401e8aef11de31145748f1d17c1259e40f8aa5093a0fdc4b3849b0aea008c4bb8395153223bc1d58ab092ef12745a549678936066c0d183fb1c9e061c4e88977074a259a4e8c49b1502195c323839f07562d945f78a8e92ef2bbc24d809b074a27424aec49b093225742368976954b13645d48aa5103e3b3476083810cae191c24d83990ad612745b68b6516f22b0e2b1839f07ee2a8a552cecd07022ea445e881f09322d8c5b98b6b08963b2c4778b750ac60e7c5524ab787ee03b2534c3ab1371247e1d58a68917b2b2c7548b15042a2b3a3b4c4d30a1e2a9a393c7270ed122de54e83ad116d113624d84991c1a0f54259826d801e0c82074c0e90ae209b476e4023804612cc26c84dd1c1a113459183e71635113640f80230966383426c8ad909aa37546228ab707ce247a011c81f00463a9c716803515a21d2c6cd8c4517d6113445e83ed07c22adc5d4891f96d22bd45be8235123d22f62658b6315da22f45ba4ab789962bac5b08b6f117b0e7c45e8a92889b384c58e8b1b07da2ea45914023903e06b424d819b0932)))) (q (q (ReplayFast.packedGroup 6 0xb6c5708bbb0b4e0b944828636990f32b467582111a8d30f611a8c8a965b302c2b18b2c948f159c7a08631124e1dd40568b9100d2019c17082e513c2336c06d80e3182a291c0ce838d011a10ec79b82a29777194473382b304e6130a523c0ad0ca22acc1aa8413148d2ace653897399ca084469d492786b202b2483cced042232ba418cce71a82084465447af801e005403747ab9ade249c559417382e620c43d74173887210843d5409b9ade233448383030df61acc4938973013605ca493c439124d26ee6e089a691c7238c21b89ba9773238c21189da91cb106421688e494cf130c70984230f9924163288a6708d2291c11e8904970327041d589c8965b2cb41198235192d2cb67a3823118412b666698f45188524166e08b2d1209293e1db83b107522a0a524c011002e01ba523cac11ade254e1d58a9f0872247221dc0310875050e0a184e30605252e0268f508eeb037c056c775015a38fc47d85590aae15544a589530ca2299c7a449538ca2299c0ed8ad909d22b84706841f0956130a11ec23d1775252e71f877517d6155c2ac835b171a3ca24a1cb8118151dd63ba8f5891ff0ea44d4477585ca38fc056825911f61dd42ac84e90f032fac79447758c9a19447a08567082e1564322854f1c1a0adc3c081f50b4e0c4c31b846911fe23343ba45298a522ec247fcdc111fe29241d28a4e91ff23fc52583a5148d23fe33486b511fd1dd66e08953129625344a180c50482377c3ba4ba1990e2ee2274c4e9040d24b65d08929083224b25d0c42d19a92e0e74884409703322c1198c0494d329a44de452997022e842948b82982b091c12e4c0b995a30bc1178d00974308d46054529846614a25c0cba11701302e1078c14847b08f4649823318152e86119823517412eee6868c3d045e332a5d9c7311bea087a5d8cbb119ea334c1078bf897632ecc5d8821117752ece10a8bb29ebf2f441a78d3a9ebb04641514f49925e3d227accf41088d2f0e1a08bc29dcb24244874c3b9876299271fcbeb1eb133ce03d8ee497e7203c1d5880a863338fc18c4bb997722eb41088bf2990f321c107821519e53d6e1d589389eb3336c79449e189aa27827a9c0470d1514a62948c0e990f33341098c86902f20b41d58816991332fc62783e719a1167e4ef83ab139d124654583ab14fd02b6056849117d6167c7944bb39ea632222cfc03b0ab2193432281db1ea23d2c00982e5176618da248c567015b02b46df859f092202b432686451b3618da2cfc2930b3e3d64794439187222f527acc65103b613a46fd8e73040d3ca67948f579eaa32141098caa9eab08541078ce89ea313a46e34f2997aa2ed41088ba4919f13a41258dc6892302b41cc89e0872308445da40ad8b4e12c405686590c9a195c32284d505ca18dc06c80e119b60e44189803b1dbe2d140d788cf06b61244794840b08cd233e01d80ad06260e24172843b0b4e0b6c25988cf1ea13d4e1098cd2919f19441518a7b119d3d467a084409e27003c789491f923e29ca2ecc4f90bb13d3e5e88ca7041e33927a6c4471e9902b634d80ad1d963d3c2d383209e9f193432283970c6d3d3649784aa9e97169c7a547818cb2193432b86510f013d2e2cf8e2a9e93339469d821317a129b61d28a6c94cf168c4b34a6394c610ac5334cdb84960b8412e4b839706084c10a8c829707325c1078cda904f35bc4134b81970608c45c04f478ac6303a60ac23118293d161178d12847b08c411e4f258c8a1944792482f9532108c48e4827905e10844134f3783be3cda799c5871e653d0e5de823117493c7e46782a294bb06ac5074a3788e22a22482ca5d120a28da375cc2f06fa34ba2f8c5f104361b6e37586db141d241e48384391e85176633585d9060d2936008801b0175254610d8a0e920b241478f895092bb052c238895c948329345208a44949b0edc5264c3b87562982152c5bd054925ce4b988d2946f254451b8c3b14ad29061d58a409e8710ac481439b873603927a0c6450ca23cb62d185e495672acc211892a9e4b168c2f346a98cde15943548d86947f029c0568d7491f706540d280e4919f3cb41404173919e05cc47d8109147d2aa67928aa89e73105c79c42bd98d2329c1428d14831b063415e4f3f90ea0ea443946fd875a29022ecc6fd0bb13cf63c28e9091e712144794f3b88723862711ce2309853ce62ee841e9e33041c78c4f379e5a007a79ac17f03993cce07f83d89e6339dc56b889496f316f45bc4f2f875222c2484c3b7121136ae2408daa9e5b196432b80f717912b065608439084224b2794c4e706793c9e2be827c9e4b0ecc1d58a8496f319ac5bc48cd838a06e40df88cc9e472b8420f4f1f8212295a78ec10d12553c66749815302e5144628883709e2b01fc03e81ae9de703ec16182788a27144c1144eeb810e06ba493c421124d3b8e00e84c107b13b7e0058013017530de08484850cc610b461b47f38bea1fca31dc5910cd218ea724c513044d37f609485bb086639226c4c65f036610cc084858f1b1124261d589088d6b37f40c681090d693b7637e8e509d7b10b421488dc9cab198c72a4e9f8772374a749c1b7060d362609385bd1b112c5e0a48b169ce70ad415981311b8d38663318107090230da63dce1918f623a26f1c1491bc539560df842d021611e472a471d837e1c72735c5090a89) (q (ReplayFast.packedGroup 6 0x9643c781bb00c214ba330c6610a4a184a7d7c2671f81316608487de8b233ebc3ea8c590fd216443f386190fb2077c0ed8d3f0fae099c3de8fc183be07640f18c9a98b3316417187b29f5f316416f87b298b331643f48faf05c21f527d7c7a502ca00740088283020e045c0ef81d918c60a1c6244c5982ca31643ef4d8983be07640ed8d3f05461f5c3ea8267020e318a62cc58903be07642ca8f6505461f523f1c6611f5d1a960d986a51c65186616986188efb36243ef46198faa0b543d981610fc6052c00e801105ae1fa43de84750be61e9408b8e6f020e1acc3be87e90faa13040ef81d9096a07743ef85b10b2a316462982310c3105860b08fc08ab7156c128463b887218ea13ac27505a11c9e33c8e3a8b7716ec39383fe9f73108c7dc4fc9848609727e3c5df0bc2196a7e2c6510c8a178a6b4c197033e386c6b481869f87170c2784fc183be077430582d09f7f119c23085ff092d3ef6650839f1945050e09481429e873d0c5eb43c18b7e0f026f1c47b1bc53cb63398f2c9cfb39f46d84fbb88de370276ec5c7056d318633184a284c30b5c130474585ee1d1238ec6a7027d0ff62de871c87830f041fe495d820e257262ccc4718b20a1c6304e8f9dba3a3a7dcc129158d1d162a987449f6f32bc681822f18613ed611a8c289f670a7c1774d3f8b8e0aca4fbc1d1005601e44fb4d159a2a0a1c69f4fb18602098a7d7c5250c2d3eb61378f72824331443c280fb02412b7656e81868c5718ac310865a9f5716942f4496f85da0b2c6f2447f88da11fc23b896e8a131424285865a94f310e40938a789f5315ec2d8485587762152166c2ab0599234649d88d1021a23c27d3c97114ae2dcc55e4fa58ce617aa597cb2f10d13bbe2588eee9f47194432285ea9f43166c2d084c29eff19ec7bf4f9f89d6171419e4ef18b8a10421c9c3931de13e76063837087a30cc409783d090e327ec43843d188220f442614f9b9956175465749039f06240a7ccc3ad12413e5e2e285ea80430c74010831a928b17444a24f779eee033a7cac08b0a3208a27c9c57f07b13e4622a83d89e7b3cf46d34f8f896212f42d84f8d8d1a37d250cc49b14313e2e2c082809f1309246e34f8785860a0207ac03101e93c46332814b08ea3c427c2c2130bb53e0e7c1884116470eb448e432995ee0ca45914f8384b22ffa7c0c4af097216c2344c207040a12dc3444eeb844a02147754f7f8b8e17aa303c4cf0c0d3df67998e909ef70d6472d41418282391e0de8e469ef319444a582b6998f331c0d74695897e12d42a5409d805607a434a809c8c0f00ac11a8606992707746494f779b2e35c27bacae1120a249a5e4c2fd025a2f247b9c5c705693dc602084dd063d3d4e21c8129113114c628285309e83256c2408a8c9d6b288475a468183aa01dc3404ccb8082332a762c1d31ea51cb60098f408c37198c30d472989aa3b1230ac481037218522aec72d0e51057e17f855d0cb5056e0af815a8eff1dfc3094f6f9b4e3ccc6cb4f0d86a63da22a1c4d30a851dfe786877e9edb12d426085a89ed70a4c6d34f6989b20c6a7a5c4d31e95069e6fa857b0aee069c2084f619ec20c8a0adc15b003d054e0a983068c0f07046dd46038c06181c2614f67807e0c827b2c011003a04627b1c24312093d8601a835a9eb300d41914f4b8a1a130a38dc71b0e093d262b3865a8e331c643874f478cf215aa6dbc0831b6d3c960278f249e8b005408c406d806a0d540364f41801a01aa79cc083016d3cde3d781189e6300541eb4f2586aa01ba07ac0f5003d388e1898e229cef0e341914a619e6239dc1d68a609e3f0bf42e3865a9dab078c2928cac8673016419c4e718b8a17926b5cd6b04190ce627783389c8317342094e3f859239c2706c58104f51ba62c786e88aff160c2bf865a9beb15e42bb865a969318041684097818a025a5a3cb49168e06ba4b3c5c30b82130a386c6791c8217042cd85e48b7716ec21385da87970f2c386810e91330184271ca7909c639422ebc1290b7619ac18386f70d4e1cac3b58ac711320f9c2eb43ff8252109c1ff45fb8bfe17ec325843d12ce16846b283310bf9377e68a8d3f050e329a568cad1162535be33a856a9a1b17142094cf58a1a0dd2676c4eb0cb5336e1ce8cd589aa0c82665c4dd064128b658685ff145a18da649c1db04a1262e4c582b8982b134c76a8544977715ec1e94b8d895e12dc2a24b1189f232aa036c04f00d929ee01f831c854f142c2a2418d8dee1bcc36f86e7031a0a9a523c64d0c8215aa35dc23f1ca11a3601e8b4e87870c441b187150d1a00241e186ba929f11ec235894e92f311ec23589789457172c70649278ba229ea482c4ef171910ee0978b1086cf181c1b340ad85fe28aa04dc43b1e4a026c056865116ca292401a806f009e3ce42558e2c8eeb04d421f45a78c620a8a21dcf5901371dd45f580ad1e820d544938a4700d2019c17080db01c6233c04d83130b4e15542ab8ab305ca10ec482863316ab127441849058ca20a8c712840d0f55169e60a8ab318f62cb452c409b97d60d547a089050136169a4f4c38706f6309a04dc5570aaa193432286511cce0b6c5708bbb1e9612ac172863718f6245c234809a920b2fac1aa825d182a24142d3c5a706451a7e4f4869f16a9169e25985a705ca0b6c21d8f1e920b15742ad864d0c8a) (ReplayFast.packedGroup 6 0x7dc2d3832a8d6b07640ee894282f70ac4739819d0c960b42095c17b03be076c35d89450882076c0ef86bb128a05ec35a8827015e04ac0ec86a5194d1aee35a80af0256073c05f81d903b6096419586a51afd1ad600884b506450cae3fe88030ff23a143d3417b825614bc008801700de071c05f84c103be00740ec81db04b234fc06f80db0d4a1aa409b86b5162606bc0bd81571d0e05d41ed832b1afe1fda195c0bf03b2077410d832b1922311c1f28c948d6b076458a46a98b8a10f436846a583b60774330822f19b21a761088cfe8cc3305c1088c2c8cbf11041ad433d83720cf230cc1b91bc515ce5928f8c834f126c0d3455395ae29821c8cf55072109d60ac827489ef0a7c72544f381f63e1a246c5ff1ba9114e1c68728819b08ec05f80cc867b198c6d542bf836623ca120c1bd1e3108e619f8e9e846f19a435a412b825608e47288236847302fc0ef81db128a1f040fb81e78de606ac04b87c88257079c05f87cd0f8207dc09585bf046e394415486f683cf079c11bc2590f89079e0e78e510df61cec15f81c50fa635cc3e541cf817e13040ef801d003612fc0ed82e3046e073c11c821b0f8a1f242a980c5048207dc3e08945057e370423483a503ce1f1a15fc1df03b6251426084b5097e12ec5334239839e077c16e82e3017e076c40288090aa6031412081f70fee251416e84c1003a006c25f82bf091a079e29f80af03ce0e720e7c2e3039d08de17180bf0476096c17180bf046e1f1435d87c8846f0b8c1728453017e07640ed81dd03c6320c0fb81c70cea0b8c26081df003a005c0ec801b097e076c25d81dd046e1fe44058945067a32341cf8c8f03cf079c1ba423783be0b7405f84c1003a076c7288df70de61bd40d586d3141e08e411b880910221fec28e808f1cfe12344a2881d161a055c5168adc88a702fc3f686bb0fdd0cae05f8829101a39fc3e541e787ae2c320f2c1e703ca09ac1348ec4857f20241d288068573200421c87a68483394436b8240852b1c4467941cf817e08ec12d417380d614ba0b5c4c1096a12fc25d8e1282c3251422040d783be076c4a284c1096a12fc25d8d3f02e502fe0b581610ab2095412b80bf0f2e1e4c1d281c50ce21e5406b86790ad604f428e87a11bae1bd43ad829508f21e6206bc2570ab2035c0e787a0852b185c3768294839f095c12a8793038a1e7c72886fb0e761e640dac42b1ae5035e3cb83a5027a1e5205fc1db03ba05ac0b0855904a206940cb819f017e095406b416f96920b9a06bc3b5075a204406b87c8827b19d471840d79016077c0ed80d7128a0ae440d85c710463d4c3d440d790161fec3d4832b0df61a7437b86a70ce2070c0308a79024e06d406b8823027a1ed404786790ad6040c1ca818682c305840b78811075620520b7c3b3074a20820b0c161039e0eec0b741cf82c21e741d6882082df0eac3cb416182d612d425f825302de073c2a28161101e20d43d68e85105905860b5825302c20bac0ec81dd015e2cb411ec3ab0f91073e0b7848702d6032c649809b02c2094c17380af038e055c229416f82d6094c5f9816b0196324c326825302de08f415f80af038e039400d84bf06ea12d400881cf08d20e742a2809b08a60674190865103b2076c1ac835508263e8c4138ab288a700740088ad4857f077c0ee8b04839f05ac0658c930a9e05bc30c866f05e20ddc0e781c507563944354878b103a202437d86f309e613dc0a785f90de21b9c3a184531b620afc2b98cf30a0e280230cc8331ca21bec39d87ad15fa205a11ec16b0196324c5f98591047a06dc30c88331ca21bb437d88350d66026c3f88e75105918660db816b0196324c2a786a909f2376437d86b3036e37041d58417103a208c3768fc5104a168c40b8e750fdd08f63da83ab0f7505be0b5825303b2076c11e808f01be02bc0b78ba10b2316443dc846b0f6d1646238847b105105be2348bf302de1eec419814b151d05be72886fb07561acc3da816f103908f628e801b097e0dd41ce8551047a14ba2aec09b05cd08f625a8011064205ac0658c930ca2094c260805d01c60d546b2855d0a3a05ac64986570c8a194417f81d903ba17ac0bd8827035e08f409187c50f462f843e8455d803612fc0b583750196324c0ef81d9092618cc7e28827185234ac6538d150c0d154625a801106420d64297c1d9084f076c79442958f3605843c841bb8aba38ba0b5c1bb0f6605ac3ed82951c721f7a14ac4270f4906ee3d2852f05ca1f540b587db0aa20c0c37b86a703be076c33887df085a042c7dc82950fc2049c0dd452f8fd205ac29787da8aa305ac3ed81bd0f4914be3d28e850fbd109e21687de837725143eb416b8f7a1e940b587d70b2218643ec801d03b207740dd8faf0faa0b7c3d984271b12389c7db442782d61f5c3d2842705be1ecc17087e9024e18643ec81db053e1f7c084848518aa083c352442785be1ecc3d2859103b232bc14f8c59189106ee0dd816b0fae18643ec8faf0fa906ee3f3816b0fae1e9417082df0fd21df43d9416b8f4a077c0ed89450fc204a430c87d9003a07640ee80111a7e0acc3f385b5084e06ec3f482e305c21ecc08b87d50f7a05240838c4902d608bc62d41bb8f4a1f9c21381290b2218643ec85f50cbe06ec3f2852f0cc21ef2297c6190fb20bcc3bb87430aa21f720ddc7a50b22))) (q (ReplayFast.packedGroup 6 0x1a0a04fc4690346066c2c981871752073c22683d50d7202bc058818d03e61e2c194878f0f12027c27286d71f1d1e2611886d71f1e296c2728b9716651b5e17183eb911e0eb4525432988d2068c0cd8593030e00e458a41f388d2068c0cd8593030e00e40e783d50c1e3e3c272878d1631073e3c481cf07aa1ae423481a30336164c0c380af065207cc3c843298f12073c1ae86b908d2068c0cd8593030e02bc24c83290dae3caa194c3d508d2068c0cd859303d6061a0f9c49b09320f4c0f98328839f113423481a30336164c0c383e5039e2ea401c8b1a839f11340e783ea8f131e241ea86b908d2068c0cd8593030e02bc0c6849908d61e4c0f188788f2711ac1ea818d09320eb40f18a1c8f131ae423481a30336164c0c380af0f161e3422683d50d7211a40d1819b0b26061c057818d0f1e1e4c17187888f27078c501478f8f1e1e4650d83ad10ed1e3e1428e510de61b9c6d8878f075a22ec16e88868f1f2a8416e8a3a8f1b0f540c6849908de078c512478b89323caa226c5930ae90f56172844c81cf126c24c80e701d60f545b8444d8d7211a40d1819b0b26061c1bfc0af0d05073e23481a30336164c0c386b9093612642ba83ef07ca2dc45fd83d31bb611341c7839906fe2cfc2b68b5f067e2da45be8adf03ae0c340228b4f0a060e7c26388b3039d164e0c085928bf3003400c811c8b2711a43c7418d831a126423c846b0bf2261c3c5859313de0b8c4d7478b893612644f245f985ca1e2a2c9c18d083219c423586b9093217e43c689ed0b263a3a3c6c49913a6195c1d589eb0a7e3d1a2fcc18d08d611e424c89ee831b12644ee846f13c60b8c4d5849b13b60b944c2867105ba26842fc81c5031a265c0d48653056a099473e478b88f211ac4f746838d0611ac237878995420eb445d468389321ddc1d686828eef22d423c88c28e8712646b38a9a831b16fc133818d060d1b5e58c844b16351ae636b874285e70bcc06286b90d551b5e36b82e50f111b5e24c86d70f161df43c887768653126c24c8ba317f62eec19447778e861b5c234864f0c8e126460183890f1a2c6431b8ba91c9e2c6c3bb8af68f231e4423581e3138d1e460f189c28f1f066c0d1818715ca040c000478d8336068c7658d1f030d1e2e50a846b14251e2636b84990efb1df423c846b15291df6546846f15111dde22583e515111d0e36b84990e531ca423d8a368e53257c235895a8e2312f425985468de318c42a446d798060de436b83851d962ba236dc00b15e11b5e1c1837916cd1b562b48f488da714dc29e84c28d8f126404d85a30ce617fc31b865b0d7714e42a089668d6b108c1d58f1a8d4b0b7c12e468b805e398231fc5a50b3a130a2ddc17f00e507960f2812f081d16ae6028c31050e308a2a8c28b18c514ce2ff8b9489cf1b1c2b544bb84361b6c74c423f843608fa1e0c1a9035a016a0fdc48902ae07ea195ca0b0832282202bc8e51771014e02b8052847b398c0c3421d82a2061a0fdc1c70da9079e022868a83cb103457085c904f9073e77d832c83773cf419c892682e7042c20e812919ae0c0a0b8c0a701c905ae01f8eaa8257139c676411783760f0206bc42d167902ce34f81e30c7e024204ec22f0139007600e80110239005e05980e9002e076c00881170f1a035c3d14117822e0964074823d0f9d045e07480b3017e08ec12e87c502561ec40db81e70605035e0358061176902ce07480bf03ee02cc0bd87c0816705c405980bf03ee03a40ef81db02d6045c12c87c10f8a035c158812311f60174271411781d202fc08b81730476096c17087d282e705c430781cf002e00440b941d99f463d1a0e7c12b04b20baa0b8c117017e07dc074823b03be07640ed87c10f9e09744a2817105be1f343d187d10f6206cc33384f91eae14ca0b8c1df03b634fa08bc0b3017e07dc07481df002e07640ed80110f821efc69f817b02e2045c0358f28822f04ac08b4171817e07dc3e0817b0f86076c0ef8d3f0fa21e8c4a287cd0f1207ec0ec81dd0f9e13e43338cff1a3230b465585bb043a01dc0f2411781d21e8c3e887bf003a004408b82e70f62096408387cf09f231b2059c0bf03ee03a43e084bb01d21efc0ed81df017e08ec260801703b212d400d80111a7e1e8c195806b0f1a097c0598b3b00c2073c2d58170897702fc11d801b00220cac12d82df01650cae0ec81db01be3ca20bdc0bf0476077c0ed84bb03ba05ea074c55101d2005c0ec81db00223ca403580df0d4a02fc0ec81db194e321406b81f70f4e108c3ff42b9813604f2074c0bf0982077c00b81d9096a076c0ee8011128a0cac79480e900d6037c03786a5087a16bc15c81f70fd620043fe85931f6d0ae60ec81db190903a60ed81df128a005c0ec80111e5201ac06f86a501d20c2c7cb80bf03b2076c15c40e98022005c0ed81d91e5201ac06f86a500de0cac0ef80bf0476130400e81dd04ba04ac35481171892329c64d8c8519561ad40fb8de901d23eda195c1db03be251405f823b002e0764008832b1e5201ac06f806f0d4a1aec12e86a90573329c64281f705711aee195830b1f2e0b7c17084c103be00740ec84b500221aea195c1db03be2514260801d002e076425a80111e5201ac06f806f0d4a10f419582e105be1aee2d48f5c865702fc11d81df003a07640ed801104ba04ac64286b50232) (q (ReplayFast.packedGroup 6 0xa82210c1f5164a0e04156850109850dc60418371017612dc6e8879a82f301fc0bc42718ba204d421082708f3707d459281111aea0fe23ccc20b02a235d408842418ce209023cbc3a911191c5e32586410bc900f61de87170e02364c01e86bc8f2b0d2438dc71b07791e4e451889f0b1e22923c7c13702211e364b381ac8f170d0465b4789884202da3bcc6d10bd2134c4b3474581c20364088474389b23ea2086c7430e8a20e408688368e8b0424085884c8e87210443b810710a51c8e3918c11098e303a391c4cb099e310a0fec1fd1dd11c860e38155030d04060cf81a5020108e611c8dd28e2b0bbc60982a288c7056c231470b81ee04da383cec7054508e611c83ad13711bf637e8dfe84c308d413046819dd21a0434946fd9d3a31ca36bcdbb0e422ada36ac38104f9193e32783a90c9e0edc50f46578cae1b5461a822f1a0d1b56118823518351ae633187448a2b14541ba468d8dfa222a345c68b07723cba345c89b075a29ba341c60308c9196e2ff816287970e7c1e5436982b60da40464657980e32dc1198c8c8ca732546068233199d193e50683ab140d191e1188ca08c5705740ac801e8c2b071c19640cd819a09422fbc05500a204422f6c0e30221179e04381108bc717d430a436f86e20dbc28a84628b27134c7878f8f0aee15e42ba85448b23171421e85ea8b17329c029cba502763122000c00100a516060008e608aff0004345412b800204aa11ec001047915d600086d48a6300047e3450980023832280c0010a1113960008f928953000431542cd80020b32253c001198d126e0008e6489330004775449580023e2a0afc00102bd11360008bc888930004564442180023c5220cc0010afd0fee0008df487f300046b543ed80023c7a1efc00115a50f2600085ec878700041e44381800216021b6c0011d050cb60008e8681f3000407c40ad800202b2049c0010125093e000824e839f000470541af80021de20d6c0011bb906360008dac81df000407741538002196a088c001035d039e0db81531c69028e3188fb2813f00ac0148c48807b12a42538363000e0cb2011c57d022100060c6809f169600d43a58000801322bc54283ad114500061b6809f1696028c1cb838b000206b45f58b1c8003002401183df06da00043238653169e178c2ea8a048047002404f8b4b01460e2c0c68d5f0002195c323849b16be2df45b483f7073e2d3c2b585631545002604f8b4b01460e2c1cb818d1abe000401e8b5f16fa2bd45b48b71061a0e7c03c8ba317f6043c0e78b0b167e039c38a802903ae2d3c0048047004500f61b680010c8e194c01e8ba3169e15d42f185d507da281201ec09f1696028c1c58397007a2dbc5b08aeb0c0e17da1b6cef90319028e05186470002194c1fc85e30cae15ac5a7836d0ac62df42ea8aa886db028c32380010ca60fe42f186570ad6126c56040a387f206345a788b30cae191c2b58d5f000212640518b7716b22dac5ba830d0ade158c45e8b63193e0e041b68b3515da140411983c287f33dec0c643dd9d7e3c821e1c2990e9e1122130cdbb00563afa0e7c49b105d000604f8b4b175206347548d5f006a3b3426c83fb0e960c8470d8377067e2d3c34688ef1166074c130800100520f740e78b5916ea2d8c0238503098e158c03c839f07862a721eec18d00ba0fe45b08b6f00ca0e7c7698704839f063404f8b4b1abe00d43a58b4f11de126c1ee81cf16b90f760c6809f16962ea47548d5f1d9a00d43a584d91c362d3c19088ef04c20004075831100521a340e9833f0652011c385800900f22d0a130c49b15da2bcc5748aeb15862b9a0d6c03d16ea2d8c3038aec83531064216890c8347290c21188fc833729c4211890a831b0984323849b0ca622a413081ad0352191c24d819b0346194c2f3818c808301043a54345897216ba0e7c5631259060e7778aa6807b00f432986470bca126c0d681a90336068c3d58441168d00f65a7868d007a084458a403d807a2ce42be82830ca606a434681f5056e09f40078ea2807b060c5a7828916a60a1401e8b1481db0f84076403d807a136c1418de1039d03b61a280ec87ab210c2108846830715d404f8b4b0306204a1e0c00b1b8d0e4e118853081db0fdc194870701d90dfe171826286530fdc1974261969e1a340e7c213159d027e04f81ad0352191c24d819b0346194c2f5818d8f562d1a04fce11031a3aa424a83530d1a07d41e086570ca613c435c83151752073c24c809f0b2211a42d1859b1f42046c29c8261073a00e479442618ca606a415b8657027a06b40cd81a3193e0e041b5825101ca007c080826104f506360e784690c9e191c31b858b0319073e04f8329039e3322194c46b093207ce23d847912f5063604f818d03e60ca41cf837f08d611ec24c83a912a90ca61948473072507ce5b483e303e50e4e24c847b12d10dfe1bf83e307ba2d7c1a98b7683e72d845d181f286ff0dfc1f481f317462dac1a98b5686ff2dc46ed8b5e86531264235896883e70fbc2ba418d813e073c0c68cc8839f027c24c84810e45063635c853f031a11c43a1418d8d7214fc04f80b192e20eac4b2409f839e2d0c35c84690346066c2c98187013e191c32783930c6e0dfa04fc1cf089a11a40d1819b0b26061c5d4809f07ca0e045b0409f88d2068c0cd8593030e1ae4057809f0c62) (ReplayFast.packedGroup 6 0x2c2e686d30b92063420681a701ea0ba22e6c5cd09e11ed62a685dd1c82172436947b1807a14f429b853f001a004c00c801b0e463ae440682c90f62054c35187b50e0e1734369471b807a1c6c3f6c0691dad1e9e4578c288f170bf4333801f1aea1e2c08847958cc230123c5c15102b20baa391c08d02a20574175471b807a1b8e26a8ec28ccf0bf42b485670a6a1fb2190c2fb022100f65f5803d01be0c8232cc03b0a99195e14787868a43190c290403d97d600f2109c1f70dc500f612b803d04260b32137c26f05a1084e411803d06aa084a190c257007a0b364828f28842700f412b8b27096e2db201ec257042615ac2ab803d01be0c841668d4f17be085465b866703d50b365f5803d01be0c8444582130ad6095c72f80e10aaa19642b080d300760b3432b87230e36085465d83bd06f20ddc6678179176217dc7a8471b9aa60ef41bc83770e363582391cbe3077a0de41bb8bf50e37061476f8f511761195e64c8835042a344a190c2130ad6095c01e80df0aae195c0f583211796199e32887a68643158412b82130ad600f406f86590ca20c8232bc25704b2084c2b5803d01be3ca432c80e11ea217dc00984e90262076c06c85570ca2199c2ae82c31ce50b361c78dc4807b2fac42682130ad6095c4a5803d17d60b346a78cef042232da166c72304ae084c2b5803d059a095c7ca86eb12961584069871a859b2fac43c403d842615ac01e8beb0cae095c2aa82cd0ac230947ca80d3070e209201ec2570ac21e2c01e872397d6208a01ecf9500791c662f28ea90bd50b3619f8827046208d45b687188427095c321872301be0b345eb879503d636fc2578d471036081c1098cea8f2b22a465642cd8e46037c324864304ae1e541668bcb1b7e12bc0f587a79036081c692821319bd0b361668833194208c410a8d048f2b158412b86430c921c8c06f832086e30dec1de4321859a0c843d3888f01a603640708beb007632ac79483711f7a328c1bd8794913703bc713488f97d62e923d3c2310f4e085467f47a783c23d0a166c0e101b21c2425b87a71d623ca410382cd1ce50c8619f803b17d6223c1908708911f223c4598231113522ce5df834f1a09223e4598231111d22ce1a18bc28e471c8c5f5884d909a22b2457c37d077922b66568bd7115308546a348a581e60476148811c8ebf1d7c6164825846a22946504723909a095c3918d27109a2fac12b86790f16158441180db01c6192406987ad033a20941ac88a9026a1eac69e48a98fe21bac38d48258c9200d4412484d84ae15844264839955e20e2443c62b05d521365f5878b0e4600f44268ca08e472fac443403d861a2fac06986eb114a309c6168723180a140c1cf84df03a200f2452c235021e328a38dcd2f0e3633aa1e0c1ed0e2612bc1e048a3895e12e42d448879f2a208a426c23518491e2e443884d17d61e2c669484d909a2fac447889b996a0d3c5d3488f86820d0c5d7484d97d6209e42686570682209a190c4b10641221e0f088870cae0d0456c8231046a1c62443c84d110e222e4458d4f069e2f7a445c34106862fe2443c235110e2e3c1a08b86910f0d3c1a18c3290f3213456c83410cad213619f8b65045212c471647198cae0d0461043bd873e0ef438c8cf286e3076c1c78370908734241458c5c8e3701941cf871a9077141c03d839f1e06019241ccb6503f120d606f8bc490672e9c1188bbe905f0bf426186a3070239ca416c5d10881043e1cf810f0e320ef2375c9e90dd520a65c28ba5046a2f5a413cc0f0466325a412c06f16ca024c16382249047302c41182331879208e60282311831208669e8fb5194d20767948ad1039e081a40dc28f1ce5205e0ff801e902b188c285854a826f171409b4813891e2a42408c6a30569203e01f8cd4901b021c5a04799858209ec25e89d08877021c11543d195fe0f4421d4667838e05dc05583df0f31176e33385da8c130fec2d7460585a2181430447d38106146a0c6c2fb02a606343e948078c96201a3d6c7ad09311ec673c87b11d72031c088480b8a96110c286808c9013390c2f285c704190b2628b82c8900f146c351480581ee1b52305c60b1725200e0178b510afd20062a085390d451ffe0ac811101ee0b423fec4bf096a1512383c0130e0d0b26164822687af10641eb463b837e18ea3fdc93b11a224a23fcc1fb0c191fde2578e728fe317dc102462f838e061a312c6250c5d1fbe6ae83d28fdb14ec31187eb8d46054a3f4c64b058a0ad23f3c2e904ee2c1a3f2c63f0bc915762ae82ea8fc332bc64d828918911f7e38981ed001a38a23dbccad0f6e31ba3eec67307d91f6e20b8f228fb3073c10547d782a6073c351820a8fab35c47b580ce83cb368c0f247d38c0a130a3e8ca190b9a130a3e7c853111e2dcc45d47cd89aa110a3bbc77708d611bc45d47cb837e20ea3e4cfa11b01182630484c28f8f0eac45347c5887e19cc73847c381f20f5a317c62f02a51f066fc8b848f7f31ac6a283e71a691a8e2e785cb09850f5635183d48f7b05d425347bb8c0611960ad84648f7337341da88ac8f6f0a1468d47b58222286409b4707803204da07ac0f50e0d1ece20384448f630b1c043844e8f5b0b1c08847a98c4618b40a947a78e1212c46df47a58e1604423d1cdc90a951e8633c863f0f3f259c2f2479d8a0212a42a5479b89ae))))) (q (q (q (ReplayFast.packedGroup 6 0x186c18a83130572023c3098beb007a096412b865f11523ca456881f5040a081c2768015026612e420a85a907b210c40d881c70606046437b86f305461b7c0d582650d2a0a944ce88d91d0a265a34ac97f012e275a218c20501921fc407281770861186e04782cb0c262fac12b8f29040a081c00584af0645184e1ac84468b9b3ca456882050fe2002c2e640e9934a264407488dc892b054444342cd936623a4074899a8597023c01e825717d60b2c166842f0887329c69d821517a10b36166835a8597095c74b8beb007a084e63d8ab2833325f44d389cb1326084c46f40a380623cda047c03d002e19e431f856b092a147412c80a305fa0fb42e38501011e1c5c6f885791af2162414f84170ff20b646d488cd127a186c6e089b48147005c33c863f0ad6125412c82570146184c34a85c51ce22b2c2d2829f0b3a110c29b8ea703320bac17d87291b520b2c2ba4695802e19e431f856b092a028c21f861288872b4422146138cf200f400b863f0ad61de429b89b6892b1c342e18f2c81471a5420b86a90cf200f400b863f0ad6147412c8257014614dc29e89670f3e1e842c4829f0b3a23bc0cc82eb119a0bec6d485750bde184c4da89ab129e186a0ccc2d9015e1fe40cc8152814735e4103849505d60bec22187811e0a038c06f80db00ce01a45c880a311fd125616c8f7b092a2b2c79444958bca19545f584d50646003c24a8d1f054523fe2f282a30caa08f2477ce9706ae13c231fc5550aae18fc6c044438b4a110a34ac679002e17a47d186d11f5616742b585c30da61a547b048c391de230a479ce9d1c42182a477c4a111de0ea44d489d716f22652477c9a5137e2de44c848e583ea081c0e7cb25039d230e4618dc111fd236e04d86670ad523460bb8744918737044d248bd91be27344d38e85138522d62348dc1115122ce01e869e915f11a46e048a99366236c4da8d8d13551dc61c6877082e706f40b9482591be271409488df09c6269a01ecbeb00791f960fa8b2501c21d1451f87f08f770cc419987ba8f7b056c23041f388d607ca3d8c19d011a35d23d3cedd08811e3e16780fb05011ae629d85350ad2259c3cf861d0ae916fe26985a8884f143c5b640f589a6107a047c5c70a021f9201ec2590f7a109c07a8679007a023c29e85370f3e1de44b385bf0f621ef412b853f087e1e9c17782eb0526360c17d860b0aea124c165c2cb0d723ca22dfc017007a03d4047853f0a6e1e3c3de86a90f6219e412b853d12ce1e7c2c487a705de0bac14982fb0c1615d42f788af0b7d184e6e08e510d62184a2dfc493119a105c41288a90b7d22be4138fac9153253c445cbd310f3350410a8ca8904b0c0c37a875b1b82184e28e86710c26209455c847b12f51e9e33c803d0a7a14dc3cf89670a7e02bc0cc85670aea1e9c1fd829f05b21fe23fac6630fe91ae610287f10016004c0708cf519b516fe4668a31129a294c525890314b627e452a81270b7e052c35c484d815e20d6361862e90670bbc17481551bde3c3a3dec0f50cf200f4047853d0a6e1ef452489670e311ef607a808f007a14dc1ac878e8f63095c01e853d0a6e077475c82c912ce15d23d3c0170f4b164c3cf478f802e1de2394c2d91b52124a074c12709c5023e01e80e901ea19e412b87290f1e023c2f287170b8e2072047c08f09a6177c40a8adb0ae91e3e07a867904ae1ca401e85671be20fb440e472981be03a238dc27d16111a567708f9e81d303d434a819501d2071c17782eb1f5a1c6c01e8d790f611a5638d803d01d235e412b819910363ca2221c8150a6108f627987a481473c146bc86950e52134c7a5829f014613dc22187231d6605d41b6823c8e53179432a85c70f7a11fe0778118877b024c3c740e9807a14ec07a85350c6219e4074879e82f711fc39440f581ea0ef40bd87a6904b11ac23889748fb7105c1ad87da8ff31fe4175417b807a14f429b853f05fa09640bd86a3104e20944088575058a379417582e9052207ea0bdc1db03be05ec15882eb015e23ea412c4c3104e20944084827947e23ea412ca2b04ee0ba240dcdc7001617342fb47a784b20ef407a803d04ae03a4333826f9af20bf47948dc70016004c02a85cd1cf20f7c17782eb0fd209ba1dec03d0f4e14fc07a825704b20e641c6839511f6066436183bd1e522414102820709da197c00a83df097210541758deb07b1107e1fd85a8877b1e9c07a803d073223ec1c6856904ae0ddc2b080d3088e3ca440e89050c960b24209841f1ebe0ef23dacd711e511e9e01e87a71af203d43d8c257040e3ca23d3c03d0c4619d407a8257103917365a286c281eb00f42b4825701ea3a8439c84af039e20541c685cc8f1733fc616822f1955173612b825901ea3a8407180db007a15a439c81cf009a08140ed856701be12bc40a87b1006a1e2a1deccfb1a560ef469140f5807a1c6c1c6803d0e3614f429b80db01be038c2b4856704b2095c3d8803501ea069e00b86a303f103d60c6801701e9063601a8f2481eb00f438d853d1d4e096401e871b04ae159c2b480e301be036c3d88e790ac2034c07a81a7067e1eac0c641a7807a09642b385690e36095c07180df01b61ec407a81a7083e348c1a08d3a834f096401e82570ace15a407180df01b61c6c3d88e790ac2034c07a841f031b34ac69187a719f503d629e853f0f6a) (q (ReplayFast.packedGroup 6 0x110a09cc6d10b8a16d46f88fa30cf20fb401e832b1e5222f40f181f503462e941ed81c50606018409c86f7055222021a6c8b51b72110c1a688c30bd7078c45743db91d619246f88fa30bd60fec1f68729039e171447b82071ae20054486824319423c9c1fb8c9b194a099c1ed860b11f1230e45a8db9093a32a21a6cf5f069a0d2c5ea425d85f2097245ec6791e5237c47bf825511c9221e7948df1117910a62148886917b19ec7bf825311c922d62f488b3925e223e25581ed08850d46447835117d632aa457c8eb085a2822450cbd30c222f5a44fc0cb12012266148827e84bb0bfc12dc25d04b506b62e38dfb03591b4e25e86d2910f10dc476452d805e14b4066486f8a2215aa431c9fb10dd1fe63fc83ab077622c22fdc5c5013619cc2fd8152908b0e9454e483f802e153241cc4b71c1e156a3e8c4d51ec106b63e881ac9067096c701826284bb00f412e482f824e2262412c3ad1351206e1d489d48e431c841dd8f98902316947b0480b82fe05dc08848078ca2201a402cf7d08811fe646383ad15551fde1d289d48fd7007c148c0f705211fa66cb83571d211a3e1d1868e89e3155c27846498caa19242f541af8c5206ba3edcc6d19560a1468c454589a6140430e85448fa308047e14289989632f41448c9c854b0a947484321960212f47c840fb81f603dc190827a89fb024427e84f914191f3633985e48f4b0f3c77847a18a2a2b8c1f6479f9dca24241d4892083fb14140fe479d9b9a22841d68a828f1f293c61d477b94220eac50b4775983a0eec1d588748e7f0e9450f473d94360eac513472987da1f62390c845075620fa386c6730f3d0bf617e87ea8da712cc2a2469592d60eb442b466b92c20eac4ac46679bca073a31bc00f1c29186e04d87a88c2b1cf43678ed08c27219c1d689ce8baf131c6cf43f3890a0fca06bc1bf01ad106e0de841a8727133c1c94171818e05c22e6c1b90e7d161600b86d288ab16143c7437388aa0e2c2588373003212cc1ec44f3802e130a0e7c1f5039d13a61458bd889cf0c3c4fb441b8836175a218c3ad122910be43183ad1381109e53f83ad113d0f7e27982a28787052473742cd9022076c15842cb896e0ae60098dc6854b161c5cf878483f3399c0fc429181f6044213bc6790bc909d62a6841084df3a247a0847908f6258a12cc7d102a5095e2ac84e8847b17dc6e34213814a02ac00f419985de185417441159d7a238a089c113022a007a0c9c66b0cca27d2074c1c7015e0392047c2930eea3dca01ec23d011e03a40c98beb002e095c5688f29120a0664413803d027a19442aa85570fb60ad422182131c4a2e0a109c313088d00f601e801715a23ca40cc882704ae096417782e9038e05543f4832d18f617dc06384431ea20c5c1e18275062a38020ccc25904ae08142748055027a0bbc174815507bd064e5f580e9007a096411e808f002e095c5688f29120a064c0cc86750cce15ac52385210aae3d44739881b00261f6c07081c70a22157413b8e2b09b218dc23486eb1375066612b8259011e03a40c98f2915a20bbc174826f038e0554523881b096e066438488d105560b420ccc1c7007a09640728f9d115a27a445e41939e52081410385cd0026005425b84b90326071c114827d02df05bc17740e9807a08f404782570f0e06640748291027a19444a5803504261dea148c0db01be038c047803d04b20bbc174832d026a04b445988b51c121c82074c08f0f0e017401e8259047a095c74b8213085e0a4416684fd01d1084e1ac82128333023c3c380df00ba00f412c823d002e095c15286750332199c2b58f79129604d43ca88b3104a0e1c64341999d2e06643ca8387070a20c431a8c86854b023c06d80df01c6017401e8259047a005c12b82ef05d2055419682b9026a22cc41282cb054a0d6461483871a790b2e01a84d5101635d215cc2ef05d205543c38ad11d2e06643ca8385070e20c464385670ad2201426a879d0c961f34168423d811e0b2c33c8257047a0ae479484270b8e179426c8f0109cd109e165801704ae10c215cc23d011e0b2c56886790e3214843718679002e096412b84270d7214f429b88330f3d08f604782cb15a219e400b8257047a3ca421885c70bca1364273800b02620c8c15a82b90afa38aa273cdc71ea212e427344319e522b4433c881d09d2081c38b8a470c3a0ae46bc42cb8cf22b2c0f68d8117ed08f63548679011e005c12c80e301b61e1c0338ad10e320d6432585210b82171c3bc86b9047a143c58442b98cf215ac09e85370a7a1e92148c42f118506c65928acd041e2c4a047c2910362023c15c82cb17d600f4217844708850b2e00b8257006a2abc41c818d0862148215cc291007a26da152c017006a1b8c290883885230a9412b8beb1e5224141ad81b10596023c12c803d082e3ca448284411b4e360c09a8e9105220ae479942cb802e19d446d42b985fa0bac45481c702ae23444578186854b06c417e808f050600f400b825904ae034c07180df01b6019c03482a505960ddc15c8495022204d46ba88b300ea0d646538d3b18520f7601583dc8863159c2b485370a7a20bc35184f08597095c0d882a501be017417e808f04b200f41ac8f75116630a45598825070a0e1c4a5873909da34e469e86251af10a965c88033051e14843fb41b1811e0b2c22382cb06a6) (ReplayFast.packedGroup 6 0x22dc1dd87c68d2b2e2459746498d460ad2242c643090a1fe2321c6950776192434a446b92f211ec23588548bd70cac0a942b588420ad2236c00d1cf1092679983d307b2251412480f8837306fc0dc44398bd611b2165c2cb087223b22e5c4b90b9639ca2d9c6430b6509c61388d2a8d4b351469c85d51a811a4614882788cff03543bb463f8cfe18fc506468982fa05d4049467f876e0ee443d466785f609e221ac435086e246a13ac48f1e1209d232ac655112110e621c8090845b0cb4116441f8cfe107a332c78f076629b232dc7b90f3919561d583bb1119157e2af81528c930eac4284319863222fa31fc3bb10e5157e0e7855e859f044416788988c1b199c6e3446d944a11b450945eb88ee11ac50a45b58c8616d22f3c15708c116d6325865104b116ce32586510caa096207dc0fb04f9169610381cf0c0207d45928207040a1fc40e78013002a196a233c60308cd0f361b383cd0985163604285e6828f003c59b413f8db21b743538191027e051c2c6458b8c3e14c22c3c25d0d71149e00b85550aae1f22289c679002e166c2d08e3a89f718fc2b544eb8cca1dfa26bc84b075a24e2215c0170c7e3d1a214c50507910ace223805285630acc15886a3034a14343d84421834a1ec20dcc1c3037220da208cca11916321441d8ca2881f105c02943c9899e3b6c0f4435197b20a2c5cc41a980160cea0cdc1a903350b2e215809081a303440774163802a058a138cd2d0baa34c2113c1cf047906c619c827081eb097407a411586160b240a9405b8666016a059c75f1709014e1138beb0166014c16581b102290cc647088e6827304e443542cb80a631ea14ec1810171014e029822684e3249c19a8af909d60ada113cbeb0885014e5f5829d00a61eaa0a6c24304b60b4c11382cb0449014e14e814d002e014c79482711046159c2b484d5125e0d6c1988d710842369a138c2431eea07b2029c25d06a2053479482a90076097401e80170166014c7ba81ff04e2095479a40538166103c01d825d029a00f46b889d905460f2476384ed05b60b6416280b916060e5c6f585751e86014c37f8878881f090c12d82d31d61014e74a8df30462014a205cf3305450a7605985e9053a053433c8017016617a42ce85a51c561b442e38f291ae215ac36885c30b3a00f42c288110aa50f261058bdd040e09244058b5a853710443d541ed84861a220b1c01302c617da0c1c00b1e8905365f580b3029a060c12e8f2903da3b3414d8f43093a21e214dc6310b65060e12e8f2903da208c3188549072a1274445414d853617a4059814d0546097479481ed002e060c01d8ecb115a24bc3d58a59055214942c38f3307920b847c1842b12690f26151825b07920f7c0ff815a8793096c131824b049203841ad80ad1ae10a6e2f480b304ba3ca40f68017029a060c411878b1f6e175449984fb1222102c2f480b3054613541c68395062a1eac1ad82a90f763cca0ccc2c50c190536059829b1e52097405981ed079209741a880b304ba3ca40f6829f0332060c3c58fb70baa24cc27d8911081e0b9416f86a50a920534131440f807e3c247bb835a8817103c499440983020fe612e8036849b0724131418397d6060a0f6cfc904860b4c185830905923b64724824d02a60abc3d64183816610b40c1895314b1060e794818300a607b4456823107f237ca0f6c5e90b4607b21fccfc9110e36521eac29105010f264118351830200de01b88130232036407080ee8413020405d40f19e120464078846683db152426a839905421f041178df2836317a479487d506b506660598183853e17a20a6c0cb01d102ce4478199016631ea09cc3ad13ad02ce44780b3029a04e42158b23007a210209cc0b3029a00f40cc8847075a248a059c88f029a00f40cc813906b62fac05981b11e520aa44828d7104123d8c124816b0816102412a8da71be6014c3c2822f07921f0440582ee81670f5405986e4829b06640a6818303c231ec0f641838886066463d814d83320534048818311e213e469d842b11d9060e0cc814d012210e4447414d829a078c0cc8a5903d905365f581e31622078c0f6814d0332060c1a88c4907f2098c12d80cb1e3a234c074840f8766246a1fcc2e311a6078c78e8c4886a3060c0f1835104c6096c065811b01d2246c1fc85271959060e0f189351daa060c6578595125507b625581ed194d05360f1814d081d0d46171811a829b053408d82e304c6096c065835087f30b8c131825b0196071c34881b11e52092c0ba862d0c461ea408885f7055e1f620a6c43903c6053417783f9081f2fac02943f98d2206c4131825b038e032c0778d3301c90f6e7e48822829b078c0a683db00a61c4c0f581ed001a1f0416a84b109ae08ac6f982331d290f6e0a681c905f210b40f181990d222e943d58abf11723b541298b8d1eea05d41fc8f28829b10b40f181990236014c0f684d7157e2a940a64351838e0604072434d8da63c3a195c2470a25066609c85e91b723ca470b8df11f463dfc2e387dd04b61b4412182490332098a181c8d700c2216a0cccb090556066209cc88f022a22cc09c888e834700f4439413982720d440f18428827317a40d184691b723ca427b85eb027216242c583db121e19ec33988fd122607146c386b116410aa66cb8d71081a103c2768bdc834722d46dc834d022a))) (q (ReplayFast.packedGroup 6 0x15c6d98d3a811b027449380df01b601a40ef806701c60974148801f013e0a0c044808d10460d641c5849b043a015c31c8c688113077c7798089031612cc403409f81a6037c04e882300d2077c03380db01c62b44148801f00ea02b408e809e815b351c61783dd1959027e04f8c2d04c232aa04fc795013e0f740508c8b0d321d642eb409d822e037c03380e31d42076c06d8069007a02743c3849b015a03ec091825306161ce40e784af097213b41b582c902a2108416782b482a30b24411869f02a2135c70d84411a7230a40b48c6882a3076c17182d5043a116c306412380d2036c0718ea10936037c03388cf03b600f412d8fc90402048c0ce82ab055e05bc10e862505d221543024123822205440ac40fb813a3a840ed80e301b6019c034820504a603ec08881510c560b9a07dc1ed013a1e1c06f803d1d42019c102820b06d6208c07180db097203ec0568117058e13b412980690936233c0ed819d02de0874312869f06b2377c3e340ad81b6038c750809d00ce02b46d381ed041612bc25c812301f2076c06f80db00ce01a400f83d906d20c8a091c359055102b675081db01c6036c03380690522007c056820b097203ea056c0e3026a21ec3f4409d822e3a840ed80e301b6019c034815b04b6027416d82e508fe02b409181730522007c0c9813504921fa20c9c20b09720f520b9c2a31b4e187c0d74123851e369c71b40ad822e053414180df01a60d640c68beb0f5630a469d8ca719f612ac03b822f10820ddc1ee409d80d2019c08b815b119e3a8401e809d09b2107a04ec069013a13740f7409d81c6036c750806900ce045c0ad81db092a044412d814d0506037c4678123041602b46ba8135054601d423f816501a61eac2208c291a76329c67d84cb0139048e07180db1d4201a4033811702b6076c24a81110246053406f805d007a2e3441188a918f6064c228833082b73a840ed80e301b6094c18582e105a60b7c74b87390c1a11fc25788a302b607bc24282a2822f045c74b85c704b619ec38c411797d6090c07180df04a605cc0348067119e3a840ed80db007a06b4276820106d6208c22684950f8e044408b85e9087a129c38582a2822f038c06d8ea101be094c034806703b6233c0d684ed089a1254088812302e6090c01e84af0ae60dac41187c709de080402e8293053e0d646f88f6105a21c1c1758dcf043a07ec198859f00ae11a42718116889b3cb47d286ef0f990dae27684b705da2e320d6c24301c6037c129857302e601a403388cf1d42076c06d803d0416171c22681ad003e1b941b5845310461f1c1ac8faa86d700f4261850d06d6208c36a457380d2019c07188cf1d42076c06d84b9097a12cc39c820b0f1a094c1218495015a1814174859d06b217a22a2ccad180a32846518563021d05ce2da824301c60a0c2b98067119e3a8406d806902e61ca4404867309721f9c1054173807a01a403380db01c6037c14185730b6a090c3c38ea103b6192c32087171be2187c2a28591082e126c17782e91046087416284690f6e1f6c3dd83310b3e158c0b989b09013076c3948673092a2c2405680fa8b6b0a0c12d857380ce233c75081f504a619ec39c88090b6a15cc257858b0b611bbe2c58f808d571bbc355477385be135a139c1b3162d09261398773049121ee3b98f328e0f1c1c1b4843d1ac90d5e1498c50835b171c3e68fa50b3616841ab81ac8f4709cc2e5458d8e0e16322dacdf11f461ca2285c4d30a1614c2206c5b50819142e28587a2900f108440382b690f313541c6854690d7135475348618b8e1f322f6c0db0bd91e3e2e287171ce21f3433d8b0888a71ea4229425984b21e3a42dc927120a3cf242cc4171ede1eaa42ac7ab088212aa323ccf70c8e349a0d4c31b063a12bc0d4418793a220340c347b18f620442428c1b11d21170633c85c0909708bc67f48479b463a7473648419ec20c6a09bc3ed026d20de01e807081af049c06b45c18bca15ac2e085c30b09135e7ad893f007a135a40bcdc1148917ae71f85ea9027208c63d481193060edc4c447f780e2014a3f2c9bd077621823eacd710fe2067468647cb94ee29aa01bc0af006d08a628b822887630ec41db8a168c7324dc31c47c7930a26044c68e8511ad1f0e31686230a7209623e0c3a915451eee6e089ac8f7307943854683891a2e343414331807a0cc23d8c4050f851e96171825a8f3b17a47d285b08f1f04ac19d478b9efa369a3c2c47b08f225022d9c4d91ecd157e52583ab14ad1406316834583ea2c9428082ed8c5a188c3d4824b0abd0b1e2578344854b0a946d342c38b6610520aec45f0c460bb20acc2e7058e05640ae82c3102e262a3bdc64b0c82151239fc77b07661cfa3bfc0e50196096a3bbc4d506bd1d961bd8cf28dab2e041d987f6838707140e143c5878a21b20f2cae103c9195632a83bb16f5045e4d6898f135e045c4cf41c383861f2a04bc0970eca2272333c6670da90dbe1b784608ebf097412c474792da0eb442c45cf8b9e057a391c7f90b1e1ac2389c5010abd17862e382b488cf228c7648466890b0aac0884101874a0ed445340cd84a204040664119890a1ac2068c48f01a204622a1cef70a8617842ef85008ccb293c33245d7870e175a37fc12f0f491b96009872287a312cc1e846c783b61f9235cc4870d8d07ce0f987468d63) (q (ReplayFast.packedGroup 6 0x54e12e81528223097408842e78496252a167c25d0fad0b2612e87b0858f0b1c3cb868c858f0ee434642b5956a2af452b8f1112e107ce0f9847108f6120455c42b18496096a157c1bd145d0aa6332803d0aa50a3e0948671084638f213ac43514c509a61c78f3884cf0174029425189ba00ca124c7e5076e21a2033c25d04860b2412d83090616019c11340b1807a02c2116c04711f508a67cd8ca6843b054424842199c8e2b1a100c30f00f21a1a0ebc38b03ad07f60ed8e2b0ab2172c12b41ef8cf2380a0f6c5071bda1b3c1b2406b808e01aa08ace49022907962ea8a9683bb0e1c61641d786e60c8c006800f064101a636a803d00d106be2458f3283270dec696401b8036064a0b9c4bd02e5019e0cf8066835b0bec3ff40c1845203020acc47902b101460288f888347011c0744171808e05c2051c03d014506867b2827483371364304411585f204520c9c01306d105ce26083d082df0ed41d98873007a28320adca070c9e0eb40d14159837e10b46304151876621120a1c3b3074a25aa0a0c1411a4a0d0c5ea414186820d3c5e5413787c62e6a071cc8901c6314c1f28cc481c70f8c1f78c4c8147050409b80a3054218b4311850f101a011c44f8eb903ba2d943d780e306561f0c17e83bc8147028c09b80470ed217a47a6414181461da409b85e906be011c7a6413780a6028e0a080a3089e003470381370245028e0a080a3026e090c79482db1cb104de0518141048e0bfc287804716ca038c3d7844f0c0218b440687a90bda024c09b87b28247090c79440a38f360504121825302461da4794804701461c520a0c14109aa0a820a0c87d05ae096a091c12302820b7443e414182463ae40a081430c42091c25487dd1059050e09181c70a1e0b9416e844f0bf2061a0a0c12301963ae40e3850f101a0b74088844f0b1a101c12387a88247071c287812301961524406814100ea0e6a0a0c1c7019602bc07282ff015e18bc0e3804701263812091c1231cf6071c28781dd0a9239e475c887d1202003400982d90736126c10e4123808e11b4287843f0246071c00980c9026608b2091c04700dd03e61db881a81b7212c6554075808e38b47a68047006a048c03a8aaf124d01d60238ead0bd2105c09185c50e3219ec32e81411c5a12bc59384151d4a12cc2588ccb00ba038c06d85ed00ea03e45cf8103050210ec1ef878e8283011c01a8123026601ba091c047007a0504520805d0f3e06f409181510285048e09187ca8283037c01e804704a61dbc5f58b6502a210fc0a041518f3e066c2128122828334ec6148ca71a460d045348821045e39e467d4123876e1f0208ec4d70f0a12044f1411789aa1dc2087c9cf0a4a2a8207dc2311a0503be35884790ff103b65f582a2815b28846da40a189be1c0c34283c705e9027e6368029185902761dc8f3e81171534161408984c6096c2ac825080eb00f43cf8141148101a621783b5074a2192033c19d03421eb202bcbd9050e2f1a023c0471722015c033818d01163492033c057013a063466f4057813a011c5c8806701be015c034801700ea011c04e803d06b21354672835f072a1274673407599ba32146748c17007a034c66c8077045e135404682b119c20df41cf83dd132a099c3b34067808e2e4404e803d00ce0d6426a835f072a20c403a8211093a329a03ac49d1a75019e1928047172200f419f806700ea20ec04482111946023628688788113011c5c88069067e027c65540758112011a033c04717221a746454047813a011c5f58c86808f06341ac8057013a037c07180db00ce01a419f804717d61e544118219046a328464d838700e9011e0238d1919ba08445f58c9a808f02b41c38beb03ae034c076830d00ea01dc0238ce9190a158c26384df07ba00ac046826b03f9011e03b830d008e0284655802b04c21a0413481fc8143158c26385d70422028465340ed9a4a337c045c211194101d60698075164a33a46428cd919ca158c0ee810f19c2022c00f80ef01f23154671828507c21b5a03ac0d301da2d3467f8cab1a76077403a828309361f6a03acb4d04c236ec03a86bf003e1c0407c83291a6d03b61088b13194e322c2a281dd0116007c07780f9189203b465240ad97d61e52050c4e10e9e1d443808685078e0cba046c5051b5e3bfa043c563195501966968ce10422328a02bc18d01be038c06d806700d200f402b808d00ca0ddc3bb86ea80cb015c04e806700d20cfc04380db01c6037c069865700c902360ef8ee701161faa032c1df15a21e54148801f00ea022c64380650a8a32aa032c02b046a028434986990e021d640468ce91a4a0194696408d84222a4c670408786b2015c03481df00ce036c071825d0522007c043808b0a1e2e4404e803d09aa0a841af848d1e6610342c686a31f4a21645594057813a037c0338069067e015c5c8808d06b21e5426a8b9101c6036c56880ad1cee1042056c1df0522007c03a84d501a600ac04f8ce919be336467284df045e02841ee869305061c040f28e2119c60fdc17a839f1cee338204fc4d5042233fc692883b1cee34b2046c3770fda015a044c3770fd9015e04e80df00ae022464383870f29022602b83770711015e32b806900ce036c07180df013a027c14181df04ba0a4400f80890222015c1ac87b880af037c04e8823124e02341ac803d1392) (ReplayFast.packedGroup 6 0xf9463840bd8c06054a04ec09d02b5006612382fd00320a3c1484023828619aa002c023000a18c413d804700a5008e30f8023017a18a41f680050afa16840ef8dfb1efe096a05ec0230b4215f4149826d04f9008e00282930afa24bc25585ae800b008c223857d03da18a43198023055e077c002861f087e17441278dfb026a00f41498edd10a206ec0e780ff017a0f62011c1ed000a15f4149818b0c52187c0ef812106d2036415580f71afa008c12d85cf0ab63e8451441218c6600142be8293028e09fc090800f003228a431986310519051e0f682d7008e23ec31480050c3e051c1f682b11db902f605e8dea855f168422341ed8c6209ea002c005028f0a4c2be8a28800b0a4c75b857d04fa003c75d81470c620b04411801905ba0aec31988471b46001430f832911962b8c0f641478afa0a4c594818b0c620da40a342878afa0a4c2d7427b828e0a4c319857d09b20a1c13f827b0242003c00c85af051b35ec157839c850f13642be829303be0a1c71584d91e8e16ba143c29303e20b041468147828e0b5c3148832828f15f41498287028e09fa15ec1cf1b8d0abe31487a0851f091411242878afa0b940008a2884cb208c03441d3819a097a000c6310b3616841328000832b005c715401d9af6003c77e40018b46187c0e9817d02ea3bb4339824f07da0b742d080010b8a00741878967034a146c12282fe80030b741438195049e074c2d088d502fa05d42908dff000216cc1ad8047051b208c34a400180023e7a0e9c1d30b46093c290828705c6193c029804704c5074e14386330c3e19cc2d1824f0a420fb42e2828d125a12740e9428d85ba3adc56582bc832b0a1c171819504c6037c02942878c3e166c2d0832904cb1e9405fc23b017e37ea123c2471c910966314861f0a361d7a127c6290c3e054a124c24907721f9211cc24f044d088e2a9853f112d085e6a28ca9050e345a0e9cd430ac63502080c101084d07462b386230a76143401e8017078e1d7c4b381d30a76005c28683c712ce188c3af844103a1074e22287f683a3074429d8f6083a3188c29d803d0a1a01b400b805306a60c7c0058258838b08e401e8a68832b3b2c289418f8af20caa099c6310699043e0e3877e81632f5c1c38b848137207c1e9405b846a0f22021c23b003711fc02d80b1091a010c5f686f50eb61bec39d80bf092a121406583b30cde00f41d58491021e2a8448e85cd0cda120430b841712a61ad454d8a3b0dfe171404d8333062a007c0538223003502c624a805b090a032c01e83b3075612440d189648087063c058804308fe02fc02d81c5007a0eac09981950e7a2a644b2828f12390656337835f1b0e1bec39d8a9912ca247454d84231589063e0218495008e04ba0b3c1c7008e02bc3bf40b1838e11fc24a805b008e0c04058413387661242021c47f092a016c02383010086071c058c77f015e0ecc01e849080871254023840f08fe00f4246805b0c1e071472886f70ed61be43ae813309f21b2c33785d90bb62cc4058863d0b6e16e42b285230a3e2ffc02183ab1031010e0b387410d7a1b243b1859903c63114021821682cf07440e98216826704cc02d41518882014a099c3ab153d016e01e89ff019611fc24a848d060202fc02d8abd026624b46e08fa708fa068c5454133891a11fc01e80bf092a27fc02d80cb008e0c040a88a8b0346122c097c43d00a5026e2098195026604bc18a8171003d016e01e80cb008e016c51a809b02a22a2c0d1840f007a24a40938e510dee1dac36f86a70ce20abc10c893b07be2aec74585bd1f09026e01e8929024e394437b872b0df619c406581bd05e224b45588dc10432063c54e815107462a2c0c881a302ce25c202dc047081e00f44948e510df61cec37b86e10ce2032c6e08a9d02a22a2c0d18971158a2ad402d809b0e7a24ec14781e315620a3412582651289016e23485ff1cd200f406581a312e2011c4138e510dee1cac35386f312521f7455d83ff1562016c18a81ff803e0f3c231405b83fe016a1ffc1bd05e204a47dc83ff02ce1a3a24ac03d092a29cc1d48a9c892b00f41db891e891b00f42cf436d8f920db2245ca591f4d11fe23f8253007a27fc242c3ab13f911fe01e855e88db214c1d6896488b7209442f44538fc2114c63882851a39114e1438550843f1d3c6c7821f19fe2ef410a8c8a83db316c6358c67180207b4632413797ca31c409b8b9c81eb18c407a444f86b21b8a12ec25d08fd113612e858c88930974344425984ba0962206c25d081910ee12e850a806f097401b443584ba17aa217c25d0f85109612e87d48843097444d441f84ba1c4a176c25d05d9106612e8690847b097411e441184ba150a068c25d01a1101e12e858a87f709743c4419b84ba066a113c25d044d0f5e12e83d687ef097444c416384ba058a148c25d05210f7e12e85fa87bb09743bd43d584ba202a1e8c25d0e510f1e12e87a8877b097430d43a584ba23421cdc25d10050e0612e87d886e709743f8436d84ba1e321b5c25d0bed0da612e874486cb09742c9435f84ba1ae2000c25d00010d0e12e8580865f09742bf412b84ba04aa195c25d0ae90ca612e8530864b0974284432184ba1392187c25d094d0c3612e849a85ff097424c42fd84ba112217dc25d08310be612e83fa85eb09741c042eb84ba0db2049c25d0125)))) (q (q (ReplayFast.packedGroup 6 0x1440bb8f7104ea110a0bbc17703bf00f40ee4177807a01b61ad805180da00d400e81d10cb61484028410f9a4a17546944051802e1cb42ee89170065007600e80511f56079a028c2a906b2008c00e838903a23ca400b805109b235ec2ce800b001e1c9c32d88fb021e054e1218264821f08147d683571ee501460e88d811e8e196c0e88d811e8e0aa41ac83891e52008c08784af00a203940e583db00d1043e0e88d811e8e0aa400e821d0e2e0d641c48f29087a008c1918e5300160a8c1e88e210ce619ec087849704de1efa00ec3890552077c1ac801d02ee00f439f891902a608720bbc02311f600fc72989311dda05dc2578f7301960834794401d803a196a0a9c10b0529007615481df087a0d640e885210cf23d1c52382770a4e35ec00e8153001a21bc22f877d1115077e15485e909b2073e0e7805283ab272c4e289c303aa269a0eec02100da014a0e8cbeb03a2005c0ee84d503be079e7ac805283bf113c79441dd89aa20540ee806709aa205419584ed0ad2159c68f83230016371c1c083d104aa0ab407a80ed161107762b4856709aa14d477082ce83ab106c46f41d18a92196c05a825b047607440ea877f038e077c48c8d1f0036042414a41d5808e1b8a0e8c4d51d81073e0c68f60835330fc1178d0e82ff170c278417d95f6060c2314179895e12e42e1879c82ef046c0e3830c82eb15ec3f7416389b215f40ca41578ab2155c15c851082a735ec3a1800d0a220d1a0a1c50d0a9607442a340438086096a09bcf510ad504462e381f881fb15646c240dd8026002c06e80df16a2024a07bc0fd086e386426b80f702220a0c19f843700660d84124813184aa0b5442d4111867e00f413640f7822200f41dc83b71332049c72a80f682230ee442e81271caa219a07ec3b9086e0edc07e89b1007a217a07ece4501ef219c01e89de81c7111c01940d9806a01aa037c04d00d50016149857d000a16c2035c06b00dd02d603a82e11cb202d479440b7897e12d42a340b58cee076c05a825303960b8c31183450b4a073c15e822710021ce476f86c2816b02d405b85390cb502de32d825f0496076c33b8541098617f4167867704be092c17d82e30c6a0b5c1848163011a12b205ac4ed096e0bb204dc61d04fd0226465811b052900ce1338bd1095600cc1338bd1006a022470e8972806700cc653408984ce01d45e8405780ae2e92041c17502fa0442040c0df065d01f62e98793084e163c1d68a8680f721c44314025814a35d41ea40238712008c01d818102fe06a40d28ec11ef635ec25884b3096a009416c82a313a20a4414081310426069416f82a305560222011c389004501de0a982c505f9008e05c80df00f6038406c803d007602ec01189191af6026c0bd8421043a038c09b8109042a31fa012c0b5030202d403d8ec10962370c25a84b3098a3b2c05d803b004205dc0bf81a9034a0b2407e8077004a333c6b1828b1901009604080b700fa0092040c0e3010201f6034830f04620a2c688407782ee05fc0d481a50592370c03b807d01c604dc10a808281030204229408381ee35641f78c7680fb0e0c0d481a51b8602dc5448a7f0106112c1cf807d1a99020e1c189c302fe055c1448cbd07ee0b1430882dd05aa050c04141578462210a03bc15700ee05e463a8cbb051635520bcc44b06f22a220abc0f71ab60fbc63c40fd8872222a05acecb017601ec01d8209023602e401e817b00d21cfc48c8023020e0c3a04dcec10966026c1ec8405016a03f41b440bb80f6369205bcb2b00861c22041c8bb151a0e9c550407d97b60854658407b80f6061405c803b00f605e403d803b1b363c4c07080d9096a367416482f106d6007c0418fbe80f701ec0ab803b1d823b2c25984b5017609a405b86db0f7a395c03e8a47049a0b2205dc15701b2038405282c906dd01ee01d8a4d017202ec76f8b0301b2038403f84650f7a160c1644025975a313c0128cbf19a2333465c8c951b2232cc18880eb0ade137c03d81d503cd06a61d2817f07f501de6ab81dd17d100861a98e5d06a606a403b80211aae083c72d8be8841f3dc40eec215198500861a9802083530d4c20081a880ef0d4c7b88f0d0d360c6c18e802114f63dec5bf84af00160cec20081dd00ee30245d58cc1070e03542b18a65007a22520eec353063a002c18d84af067610047b88a7b1ef61a6c5bf80211e1a0c7c03bc077042a158c1088b8b173613a45db8235070e3d8c2148bc080ef077461c8c7717ce356406a828b041e098467880771ec6342a18fcbab069e3302187cc5f189e08c46404269807609a2178c3891e510ac675a8efe855f3c0c1a44295852a2e641578c6d052a2e6401a821118aa0134158806e852b0a5463642b185620a545cc42b1806a011c70e82951732315410882af84a2312214ac21517d631220f6c35503d909fe313815283a315a40e8412d8c6a045a040c2c113a202043cc84bd051e09fc0c583f7001e04b41b485ba8007000c1cf82950e090a362ca8c70840f081c1b9896f11c909ee1a88ba484db03e40e2424f80021f120f6c35300a5077e0118959007a0eb4427405f9182017a0ddc9071a9106b666e82111a31056e6888c41045e33420a3c0cf00b207fa0a1c1ad014a02ac16c832d1aea1c6a090c1f3111503fe2f287170b8e239205ec32107ae100c05e40f787c6) (q (ReplayFast.packedGroup 6 0x80409280c30321039e55a80d714ae24a40738a73022628f416e8abd086e3eea089ce7f0035039e08981c7156a035c00d8047016a05c40738a9d0be228f2089ca57125211a46e0843702ce29ca073c0af106a0e7401f83750a2a146416c82dd02b1030600d823b01ce030447940e794ae11a44968dc0818b010c494892d01ae0314244848712e22af454e812f1c32289a062c1cb01ae24a40df8043125a05c45588129003608ec06088f3147a2a7400d82f7125203144a886dd04e625c4057813e8087010c0b980d7153a039c244848712e22af4089812f803612ec1698a3c82272af44b88929008e289c79d812f1575039e05a8047002e044c54e81a314ae039c00b8113034604ec4b881971f4d04ee4948047082e29642e2813b052a00fc0d0413b82762f4a073c67112e224a400d8a2702361fec1208b9d19023a4c07386f30eda29720d1c017022625c454e801b0476072c0db811b0ff6068c20b8a591eea28d421281f718ad06de00d82e1157a0b4c06b84bb1479068e4b88929144e046c3fd8c7d087a2aec3348f3b044e2af416b8a3c82e7006c11d80b5008e005c0898971036e12040e58abd0cee0b5c29982e11b72216c0498f288227071c0d181fb06ce05c40d280c902e6044c0b5831306a60b0a0dbc97109022af40cb81b382361fec14a4197832e0b6c51e419794ae19c40db83070de606ac54e86b1003625444ef409b9b42026a07bc40101ed01e603c8507055d05ee1d68a51146620bc492416588f21fd2086c11b021a0a520afc02306b504060d9810081bb00bc06e806a81f703ec6a5414989b60a5c5f8411f833e065c1a140b7816e0c9207ec5950fe502de13c80fd083100c6018806b0892047a05ac047007a02d43fe8b8d016e0e541cc814917d6057c0b3812082bf1b0c0b28f2882b30bbc5848931109902d60ac8017016a19cc05b85390a8200f435d870d06da0f740af825a82b3056405a817a82b3056405b417b808e05ec0294173862a05cc711417b888202dc023817b0a5e07e20bdc6230c6a110405b8047014619442ae8353071a0e646f5822d0d8610541688ee3016e011c0a48f32816f02dc01e86f082cb072c129823c8223044422040b7808e014c01e85490c6a1c4402381650ce639c438b80b70a1a35741c4820b02f6222a105c03d0a9218d40238ecb1a3e20d20d9c03d043902de01e8549016e059477a84d506d9059601e854902ca18d4220804705ca188c1de84030632117c0bd83891115059672c803d0a92110477a80471e5214042e8820b00163b5a0acc2e302cd052601e84d51d9602341ca86c30d0503e63d580328107020c08f40f7866a0cdc25c8f3081af03dc0b280890292272407b89df090603e4473810901ae279c20e81b305c20b4c4f989a318c2372c71940f789ae08344d8815911ce135c10689b105be26244ef810b01ee035c74689e6841b05244e482110419052647380d713ce06fc21181490cd2083c4f989df0836163c6fe89b113120b4c4d185e30ee5083e4ef81490cd2239c0df80d713ce106c6fe823913610526109814913e6083c0a489f30426086411cc2e11311086610c84d701ae279c4738423037e04a4083871d0432135c357861913bd089e0df84a31b960f0a0a4c21909ae084c06b89e711ce108c0df83770cc6173424087330e6a1b9c356875b044e05241e185f51d36178c19e8dbd128e0afc3c185710b2e1d546da42279346089c1698988844f035c4f388e70846386210cc21305be2624113821913e5089e17182128433035c4f388e7025239544ef42139362035c4f388e70846370423482130ce204a410c84510d2a040c02e884c8427135c07c847b13bd03e610689b081af035c47340f788f2277a06bc6950426266407c89b101ee27c406b89df07fa0562109c0d713be03e44d882df1312042c6d3829501e703cc74040f981ae0c0410680f902ce2724108c47713bd03de07b80f981f226f20acc2e313e503de4ef85910ce619ec4f98e851361035e26b821113e6035c4d884810419035e4ef84d7042227cc24081b302b210b408487370e6a1a9c39286ad1c66268c16989891e7603dc06b83f313e226f44cc83bf087a365a108c4d70422262410989df085a38e2109c2e1136108461418088841f0b5c4d1420d9b82277c21688e684131eac220803283132c3c0c48e4c8353194c0d48231046a307a0c1c0170cf23b2c27d40bb872e02ea05ac03d0169037e06f8d9882e717240b94085810a0a3a07ec03d01f902861a080a081a3060c068415d82ba1182103cf6d08cd07e62a0842e83eb037c1cd40978ad2159c17d83d9012e0f5a0efcb8d1c1d01c61ac807500e101de33382ad00ed06be6c085c0831f0a54655828b1a91055e2bb818e82a7005c2698d790a9610ec783409788ae100c19540938b4a081a043c09300d50146028891880fb021c656407b844a0bfc006801300d623ea02ac03d0fed014601e8431107900260ef801d03a201447bd8521148e054c32285570ab20bc415e8257001639cc6bd8323096600f42a7855900f607d404b86d90e4a055c12b81010012291c20b8441100a3a441df805500fa0fc42348e5704dd01562ac8645148e0af402a80150a4200f44bb81af1afa11640e6823882a70744028856b0cfa3dec1c4802305e2054c12d4177807e0972028c03d003a) (ReplayFast.packedGroup 6 0xd6423c888a812f11e4556403181b60d6476580b30136036c06184d5018a0c8c1a9835906ee3b2c7948067012e163c07a8031078903d606a807910d9030e26a80050186005206dc09b018a036c3a580eb96aa2aca06dc04d013603140358052818b135418a803f006a0314002800f00a5026e02c808f89aa14fc318800f03cd0166047822300b1026635888c508661c82047cbeb011e196c1ca805901320d6404c86b105ce18c4559883107d206ea04cc64d0c8a1944794824b083d023e02c863100b2196c29c801709aa1c34047835903f203e2047c0590cb614e400b84d50e1a07e40f6865e80b32fac26a82a71cd6005c34a808f182a0ca400280590029023e26a8549072a023c1cc82a10d621fe4077815b0b2a1dd416f809a811f046426a82a10a920e541cc815b011e0e5401a888a811f15241ca8cd50e4623142f48359111501e601880b301b608546458fbd194601e46504031970a2ef41178ba4802b00c400a82a3018a023c094809903a20ec40b74099818a0054151803109aa14e404c8091002e1c3204cc0c5011e04a400a82a30062174c27e80c50132023c09484f5002a0a8c0188c2d1022028c06d4099818a023c0948098811f023c05a80c5002a14fc00781dd0fa1031600a82a30062031401e809d022e03ac1aa83590bd20244019810f04e20e7c43a83b5093a07441ca86a481d7031400a82a30062014c01e800f035e0e641ca888b016603ac06a8bd901ea0eb451140f58dd21e42075c87f08f221da04ec0c5002a0a8c018803d0139031600a82a30062023c3274099802a0a8c018863e811f00541518031016a1dd200ac4d5011e005c00a808d07ba18c460a85491cd60a84194839507320c542f0809901d605d41ad81df019a02d412f4099802a023c31880b5182a02642c8867b0d62026e32a8e850e4102660478015016a3ec4318808f002a02d460a80990b2219ec5288a5f075e224a04cc015011e02d42a48399011a0c5460a801709aa0a842f0839507ba39ac19480eb02ea0d6c0ef81d2802b023c05a801709aa159c06283530136045c0a98099062a1aa42b3856905f2054c2c2817f065217bc1ca853706ca3b2c7548417002e162426a851d00ce192407a8efd002a081412a81c3023a13ac0b283ea824f0e7c5e6411d911602cc0bd849f10da212445888831126036c7de8127042a114207acecb111602cc07a811d025a1d1c04a847b117504b623c848108d903d62f382d91bc9026e2d385350135031604784d5039e005c29b853f0ef20262047c12d018a159c2b480f51d5e18c40228ea90ec2002c79483290bde16240978255011e0812097c03d0a3a0b1c445868b094213aa096c631018a15a42b382f9002e3da429b87790b7d04a629f8e5c818b1354716863107ba39ac0628c14806304a42298283006204ca094c031050604cc141816b1aa200c426a82170252003c7b3838d016a057435880ef06fe11aa094c80f01d63544141816b0062203c05a80170bd2085c26a865b118a03bc11485391a2a10343d54031802e0a0c2b3856900620be409485871e1d00c601e812d0a7e114c1cc85ab1aa20a0c0b5838d02ba085c018867f00ad04b62298d51042e074414e83850b5504a62b485670506066a092cd3f02c1021e01a80868227269c74289cc821710b440b4107889a10d2082cf69001d03de0d78446813313542d481571829016614f8098809b013402c835a813318c404c85ac81d70d5402940e7899e07a2037c03500dd0316194805281870a7c1b240bd817a0e1c1c28d42817b30bc1c18c2a812f35245ec8215195d0116318836480830d4c07b400f8046113c007804500820744059809706fa2f32022c44f03a2008c1c4888b070a02ca007c389004607440078044812f13540a14045980a0e141be8ca9025a328a007cd1f052a08540f0844f0042008c26a8f29016634940c78d49008a13440078d3701d6019c0a180db09ce34b2007c44f004602cc0e884d5064602f40078097070a350205ec4d50646004400785491dea278431680bc8183042c14640999f1e1de41a6401380260034035408b8586110203dc7750c861c84083829480c73b242208f070115011e38f81e880871ac40808043008e0b8c17081b2808f2af406b80430036018c513804701320b7c4b882d30b9a362c51e4047957a010c0628ab50be6011c0318a2701ae006c16f805312e2105c16985cd02961aac51e4063925206fc021828300c6031455a85f308de18ec55d81b3008e2a7402180c5156a035c494801b00a60b5421e8a3d1562053c09482f280c729cc04c80c112e202bc14180d70086072c00d823b12520b5403181e3147a01ec10d8c8b0f0e2ef2060ce1912510266494843714e5010e52b801b01ae010c04c82dd1ca228f411f8a9c8133010c04c801b01ae24a452b81bd157a0c1437981ab018228f44a88a9c818312240fd82d902d63a72021c0991252295c0de897100862af418286fb0e76030c2e6404394ae035c04c801b0bfe121c7348e510de606ac54e8951075228f453980430181030e494892d086e010c539409994ae24a400b8ab501ce25c404c84711ca2370437d892d14b210dc3598a7312ba0f7c5134099956a25c40a58a5701ae006c49481bd05ee20ac55e82b5060a062423a80990df61bcc37686b3035608cc0b68a0f020a))) (q (q (ReplayFast.packedGroup 6 0x75c5e783e7020100be0018bd706f602c40888bcc801f111c07940018002014c028840680033aa47d180fd0b42166c31985a30f3a028c2e381791be2000400780351af60e7408c8e1f006100062d1800f0b42028c000802f163e01cc3e940518b36168405f819500a101de00a80a680b300542b5404584660ac201ec0d71292025401e400f80a601142f4800f002a2e4403c80bd0452026468a400f801e016413e8279002a1b4c16b806c80b302e4029400f81e601640078053002601dc04384bd09660c540d3408780a60c240c5808680ef014c05c82e7061601da018c83900a1003e0188631001e00c4061808b002a01b42f486d5155208a40f182e10e7d022e00a86f080b300540364017802e022a001c00300b101ae001806a811f000c04740998006026203dc00300f5047e00183028233000c08f4063802e018a086c0030219045e001837e8227005c0be4111800609a2082c00308b503ee00b814681f3005c0ff40ef800603ba079c0030fed03a600181c281cf000c3c840d180060342072c01708c50386001872081a7000c0dc40cb802e0f32064c0030ff1031e001865a817b000c3ba40bb8006190a05cc0030c6d02d600186b0815f005c32c40ab80061f3a053c0170e4d029600186948147005c4b34093802e1772046c00316a10226001889680f3000c4624073800601ca03ac003017101b6001826280a3000c12f404780060732021c00310fd007e00b801e807b000c444403780062212013c00310ad009611880470725006e3d58f4e802303ec657400380ea014c00881c70036000c493802501ca02ac0528110804b249c0d287a68007006c00881c700ea00f4012819f034a032c06480c7120a08f418b8141095e12dc16680270efe0b8c16f8b8d0782208c06b8069038a0ecc18a80f31ad2000a013c0af022d00960ed801b0022071c03a802501c9006e00881c700ea006c028802701d2045c0724027833e032c1b9401b80ea35c43c0401180ea1e0400880a3016a01d4029803d17d603e4082808d06ee0ce403c826c80232fac008803700fa0854013805100ce33fc02184d700ea014c00d825b061603fc044829f00d9006e26b803700fa08546a3807504762ecc0598b030176064c010888b0c2a11cc00d4043806e01f403380928023014403a8011067e0ce40a0401180ea014c0288beb007a035c069804306a606cc0a680111e86208c32380931606322c1b88ca2804f009c028c0750f01009e5f58026806f01d4093402780ea00f402880b500ce00dc06b8127016a00f406b807d09ae01d4013821519fe351c044828301ce1b1434b873101660fe40364093842a33fc1188d46806f01d401b824b0476014405a806710463d0c0ed805308820fe400d829506a602d403a815f072e0e3c01d80a70626222c2a683ef013e0964045403780ea014405a8067104603847a181db00a600f412d89050616057c1cb803b014e0c4c32f86c7006e222c14a809305c20044031809f0c220fbc78b409f87ea32ba049c905054a024a036c1190529014603a82b2800701d4010805117ae351c68080031a4d01460698563185a349404f83ca804334b42b18d2e802301d4456400d80a2007400885ad092e0b6478381011af60034095838900460b7c11588230225004605e801d00da1364727802315de35ec008800d02560e240108ec90b5a3c1c16c82df058607541158822817b04ac01180bc811713647648f07011504ae00a841080db125c26c806d1d4e0e24137888a80db136402980751d860d54036405b870e016a08ac015148d042e170825505c62fac00a82d701c6148408a88230111038e08580e3007a0e5c05c412981be014a085c18501c503f600a8d6e81c719d400a8e03002a19d401e8a470f4a1b3401c8b5b057a037c794404381c6010c487842d00660c9c08580fd036604a47968a7c8253243c08580fd12ae30dc02140fd80860b7c17182d5141a03f453e410b8086243c216803301c629140858e3908f2255c1278a7c81fb03f451c40e3921e29d4071412797ae04762b18bd4823300f419881090b3d045e03a815f0551043e1438edd1e4d0096055802480b3005402c40f9816a13d205bc67d05aa02da06dc45306523bba027c0db17d6043c00a803d0066013c12a81c905aa1cb40fa82251025013e01e80db0066013c5f5810f002a31ec165825b0ab218dc45580f91ade16b45fe8452821f00540ec40f98a5a208a07bc6790135036e1ac883680d7116c09c8613078a3c2c37d873b0369013e027883706b200ca027c03d002e03dc20b872d002a00d4035854d009e036a07bc20901eb005421540db8a42104a062c0150a41027600a8f46813700f400a8832811f005c2328e5716b5015600a81ee8063152400ac08f00aa134c2b380150062026c0a9884080ab015426a80150062026c435884080ab0054018809b001e0d6a00ac055055214f45f580f71ece001400a409b83da15a42b3809b020a14dc26a8f67072a0e3402081b1018a2fac04e82f50b0a04ac22a84610331031604d853f0041030e5c880528137063402940318a7e045c01e8beb0061025e0938bca80633b2c04d80c501b60d641a984d5064600c41bb8f2900ce01e430940318136036c02c80c309aa031419181af06b21d2c018888b012e03d41d688c881eb026c062874b01b6) (ReplayFast.packedGroup 6 0x340008440800b006420b80d3002a00746b984790e6a1ab43ad8021003e001400583ad001100863f183ab077600da002c145021238cc00240178882003600c8017003e10f400682370029006600782df05aa00843ef82470616072400c801b004a00a428b80db00420b7c16a808505d63a02014c2d505be00843ef830b039208ac2fc80190036009c22981871bce10f42ef8d3f020d008616f81f10052009c007802106b23ca2010c0210059009e5f580670006009c411402d84a2014a013c021000e0c2401d808d004d00ae1518453003500a60018822804f020402940238042008c0aa807f163e014a011c053025207240404021801e008400382e105c61adc013402180460d64010402380460c4c6df402180460e5c010888a800b001401e4027800a01ea012c005022d008600280ee803f0014070401d800a032200dc0050179005e00280ba802b001405a4013800a0292007c005011100360028078801700140134009800a25aa003c06d000b001433a810b01350016003800500ba2fac05980d50012002c006867d00b2155c2aa825500ba0c4c2798beb022a003c08687a310390036004800b062603dc007801309260e2c0068207033a3b240628015082e0a6a00ac00900160c4c07b800f0026124c1c5800d040e06740198353002d003600780090016004c00682ef09260e2c18a811501e203b2006c00900160c54452800f17d61c5407b801308d2001400a88230019004e12d8013001200140058015073a0c4c02a8ec90dfa002c0048313002601547648f071502156418a81150036033400e8e6901ca03ec031804c803b004c004800b062a3aec02a8005002a003c0f981a90019006e0048005001600541ce8315022a003c247811306e9004e0058009062a0454007801b008e03447848177000e044c12281f3000a00542b08d411856350c6a28cfd0992004a00dc0f7003a11045f5800b002200741ad80cf0035007600e800b003e0d640c68ae0803f014c00e800900160c540078353008e3a4409a8009000a00541ce8115018a0adc3c58e6908ba0dac07c401d97d6003c0028011000e0a5400e84170166222c04f80d507de02aa00ec00b0f6a0d6a008c05d000d003e004804f002a0014008800f0ab2095409e80e917d601ac0918822801f003c08a804f17d6096c33e881c8023003c004800b022a013c18983150cf2015407a88e51aee3ca2007c00900160c4c0078055013a06bc03b81630b95003e08a804f00a600240058313062a0d4c22089271d221e2c24480cb1cd20f3c101801e8017003c5f5867901ee095400880ff002a1d840058136802320dc79440098022001400a86eb001100460348beb1ada001400a8822800b001402780de800b00140c181eb0cf201646c0816309b207f47944005803a014c002818503020acc1a9801d17d6014c071803b0222008c18980a90cbe031408a8063107e105472b840a800b014c223805306a6038c00282e917de096c00e80530222008c6f580a90cbe031408a80af082a0f5479982451611001600e8beb01c6005412a82df05aa07240c08eb1000a054409880b70b5a114c08f8091004200442c780e6803b2fac071803b0222007408a808f0241008647a8061008500761cb807480270e1c0568730801b041463d8dc0800f0014128800500e2001c2e98033013203140094007806600340028003000e063400e80250042328c6968d210dd6309c267834b09be019427f874d0ea636d40338cf8804b009406286d10066004e0c680350026024c3d5402580de031c1c580ea803b00741c78db6803b001c0378064800f00cc001850306f6007403e8cab098e06341a5835d1f7a328426f80a109fe1c3c3a483630e02001c397401d804a0374267806f01b202e4330804b0092181c01581c10506020c14a86a1050a00740d684d9021d009611a80dd0006208c0338794803b352411a805f031a34a2006c005000601bc6434005800a2fac5d280670721001600e8b85000a102414a4005800600347a18ba517ae2ef4282802f005a001426c8bd50ac60f2414280d7178e058c04e8286800b00345d2802d0206000c5eb84cf177a00140178bd904f62284012401d80062f5c0068ba5099e2ef40028bd3005e00ac00e829502d20474022401d801a2e9401580031e862f5c5de850517aa158c2eb805b0e9e087c14183911b1e08ec0b5890504422f3c5e582bb0622137c14c856d04d60e845e3400d977a137400688d5052900360028bd3005e000c5eb800d11422f6401c8bd5170a131c2b1816900520112006c00517a600bc0018bd7001a2f3400e87570d2e00c40888b84806305a40148ece801b003400ec01d15962f6200ec00317ae141401784cd023a14aa006c35d000a2f4c017800317ae1d3c6c987651da2025c2258bcf00821274019400580620a5400e802f0c6600145e6838b03ae00340808bcf07c200ca002c01d09b200145e38031052a3b345c2800317ae00fc5d282850c0d00fe565801c806313dc00ec02f00062f5c5ec8031072e008c004801d00662f542b181e4806300c401f8beb00a20a0c498805680a32fac5d28b850056000c4148bd717b21334017860703d2049c5e686c107161d4c004801d020212942c78a96806300c41cb802300a500c65c28beb052a2f640018bd7174a09ec3038bcd0716)) (q (ReplayFast.packedGroup 2 0x4a001c01100a50006003800d0882000401180190006009c1ac801505ae0b4c002800905820524294400980020b5c1698019001a008c33d8015061200142ef8003004e0494083860b092607cc6dc81a8800b046c00d801d0182007a000c019000a19dc000801705c2046c0f888611b020c940154001800a) (ReplayFast.packedGroup 0 0x1800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23592 : (runProg 6 (evenMask 217) (s23592,get4 s23592 0) p23592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h48 h76 h84 h86 h88 h92 h94 h98 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,Z5530,Z961,Z961⟩,⟨Z2217,(R (R Z6889 u28 28) u92 92),Z2217,Z2217⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z226 65),Z4828,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,(R Z5790 u103 103),Z1287,Z1287⟩,⟨(R u48 Z2364 48),Z7168,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3317⟩,⟨⟨Z455,(R (R Z5004 u76 76) u103 103),Z455,Z455⟩,⟨Z1606,Z6140,Z1606,Z1606⟩,⟨Z2700,(R (R Z7432 u28 28) u92 92),Z2700,Z2700⟩,Z3642⟩,⟨⟨(R u94 Z714 94),(R Z5329 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1934,Z6714,Z1934,Z1934⟩,(R u113 Z2953 113),Z3880⟩⟩,⟨⟨⟨Z35,(R Z4638 u103 103),Z35,Z35⟩,⟨Z1048,(R Z5564 u103 103),Z1048,Z1048⟩,⟨(R u48 Z2248 48),(R Z6943 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3211⟩,⟨⟨Z270,Z4873,Z270,Z270⟩,⟨Z1334,(R (R Z5822 u103 103) u106 106),Z1334,Z1334⟩,⟨(R u48 (R u40 Z2469 40) 48),(R (R Z7229 u28 28) u92 92),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3418⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5033 u76 76) u103 103),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6228,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2762,(R (R Z7652 u28 28) u92 92),Z2762,Z2762⟩,Z3704⟩,⟨⟨(R u79 Z749 79),(R (R Z5356 u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1983 40),Z6749,(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3002,Z4046⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4744 u76 76) u106 106),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1154 u24 24),(R Z5709 u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7033,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z308 15),Z4895,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1478 94),Z5860,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2538 113),(R Z7280 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨(R Z589 u28 28),(R Z5087 u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u40 Z1824 40),(R (R Z6460 u28 28) u92 92),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2796,(R (R (R Z7682 u28 28) u92 92) u116 116),Z2796,Z2796⟩,Z3765⟩,⟨⟨(R u15 Z766 15),(R (R Z5382 u86 86) u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2084,Z6787,Z2084,Z2084⟩,(R u127 Z3045 127),(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4789 u86 86),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5753 u103 103),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2343,Z7081,Z2343,Z2343⟩,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4944 u76 76) u86 86) u103 103),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1539 94),Z6032,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2598 49),(R (R Z7335 u28 28) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3566⟩,⟨⟨(R u79 Z660 79),Z5162,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,Z6608,Z1893,Z1893⟩,⟨Z2859,(R Z7849 u116 116),Z2859,Z2859⟩,Z3832⟩,⟨⟨Z864,(R (R Z5401 u86 86) u106 106),Z864,Z864⟩,⟨Z2140,(R Z6860 u116 116),Z2140,Z2140⟩,Z3109,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4482 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5544 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2229,Z6911,Z2229,Z2229⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z238 65),Z4846,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R Z5797 u106 106),Z1298,Z1298⟩,⟨Z2383,Z7186,Z2383,Z2383⟩,Z3324⟩,⟨⟨Z472,(R (R Z5013 u76 76) u103 103),Z472,Z472⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6164,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2727 113),Z7467,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3649⟩,⟨⟨(R u15 Z726 15),(R Z5337 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1944,Z6723,Z1944,Z1944⟩,Z2965,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4654 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R Z5570 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 Z2253 48),(R (R Z6977 u28 28) u92 92),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u94 Z3216 94)⟩,⟨⟨Z282,(R Z4877 u103 103),Z282,Z282⟩,⟨(R Z1366 u28 28),(R Z5835 u103 103),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2518 49),(R (R Z7234 u28 28) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3437⟩,⟨⟨(R u15 Z519 15),(R (R Z5039 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1783,Z6264,Z1783,Z1783⟩,⟨Z2773,(R (R Z7659 u28 28) u92 92),Z2773,Z2773⟩,Z3718⟩,⟨⟨(R u79 Z753 79),(R (R Z5365 u86 86) u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6756,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,(R Z3012 u106 106),(R (R Z4090 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4750 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),Z5723,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2295,(R (R Z7041 u28 28) u92 92),Z2295,Z2295⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z331 79),Z4903,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1482 94),Z5964,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2543 49),(R Z7284 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3500⟩,⟨⟨(R u15 Z621 15),Z5135,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,(R (R Z6476 u28 28) u92 92),Z1828,Z1828⟩,⟨(R Z2803 u86 86),(R (R (R Z7686 u28 28) u92 92) u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3793⟩,⟨⟨(R u79 Z787 79),(R Z5387 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2107,Z6817,Z2107,Z2107⟩,(R u127 Z3056 127),(R (R Z4282 u86 86) u103 103)⟩⟩,⟨⟨⟨Z180,(R Z4796 u86 86),Z180,Z180⟩,⟨Z1241,(R (R Z5761 u103 103) u106 106),Z1241,Z1241⟩,⟨Z2348,(R (R Z7113 u28 28) u92 92),Z2348,Z2348⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4950 u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6072,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2633 113),(R (R (R Z7340 u28 28) u92 92) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨Z689,(R Z5167 u103 103),Z689,Z689⟩,⟨Z1906,Z6628,Z1906,Z1906⟩,(R u88 Z2900 88),Z3858⟩,⟨⟨Z889,(R Z5406 u86 86),Z889,Z889⟩,⟨Z2148,Z6872,Z2148,Z2148⟩,(R (R Z3121 u92 92) u116 116),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4590 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R Z5551 u103 103),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2238,Z6915,Z2238,Z2238⟩,Z3194⟩,⟨⟨Z250,Z4856,Z250,Z250⟩,⟨(R u94 Z1320 94),Z5805,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7196,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3357⟩,⟨⟨Z484,(R Z5019 u76 76),Z484,Z484⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z7485,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5342 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1959,Z6729,Z1959,Z1959⟩,Z2978,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,(R Z5601 u106 106),Z1083,Z1083⟩,⟨Z2257,(R (R Z6981 u28 28) u92 92),Z2257,Z2257⟩,(R u94 Z3221 94)⟩,⟨⟨Z291,(R Z4882 u103 103),Z291,Z291⟩,⟨(R Z1388 u92 92),(R Z5840 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2526 113),Z7259,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3455⟩,⟨⟨(R u79 Z555 79),(R Z5050 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,(R (R Z6304 u28 28) u92 92),Z1799,Z1799⟩,⟨Z2778,(R (R Z7666 u28 28) u92 92),Z2778,Z2778⟩,Z3756⟩,⟨⟨Z758,(R Z5370 u86 86),Z758,Z758⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6762,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,(R Z3016 u106 106),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4760 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R Z5731 u103 103),Z1181,Z1181⟩,⟨(R Z2318 u47 47),Z7051,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z349 u103 103),(R Z4918 u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1499,Z5996,Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z7289,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨(R u79 Z645 79),Z5145,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1838,(R (R Z6488 u28 28) u92 92),Z1838,Z1838⟩,⟨(R u63 Z2814 63),(R Z7795 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5391 u86 86) u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2125,(R (R Z6824 u28 28) u92 92),Z2125,Z2125⟩,(R u127 Z3063 127),(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4805 u103 103),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1264,(R Z5768 u106 106),Z1264,Z1264⟩,⟨(R u48 Z2352 48),(R (R Z7117 u28 28) u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u65 Z437 65),(R Z4976 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6090 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),(R Z7385 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3613⟩,⟨⟨(R Z696 u30 30),(R Z5175 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6672,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u49 Z2921 49),Z3864⟩,⟨⟨(R Z914 u84 84),(R Z5415 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2157 u34 34),Z6876,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u63 Z3125 63),Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4623 u103 103) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5557,Z1023,Z1023⟩,⟨(R u48 Z2243 48),(R (R Z6934 u28 28) u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3202 u30 30)⟩,⟨⟨Z264,Z4865,Z264,Z264⟩,⟨Z1324,(R (R Z5817 u103 103) u106 106),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7200,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5026 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u98 Z1757 98),Z6204,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2745 113),(R (R (R Z7575 u28 28) u92 92) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩,⟨⟨(R u79 Z745 79),(R Z5349 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 Z1969 98),(R (R Z6736 u28 28) u92 92),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2990,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4737 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5669,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u48 Z2261 48),(R Z7024 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z297 u86 86),(R Z4887 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1393,(R Z5846 u106 106),Z1393,Z1393⟩,⟨(R u113 Z2531 113),Z7268,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨Z574,(R (R Z5080 u86 86) u103 103),Z574,Z574⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6404 u28 28) u92 92),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2787,(R (R Z7678 u28 28) u92 92),Z2787,Z2787⟩,Z3761⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5374 u86 86) u103 103),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6775,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,(R u63 Z3023 63),Z4170⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1228 88),(R Z5736 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2328,Z7069,Z2328,Z2328⟩,(R u127 Z3261 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z4939 u76 76) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1532 94),Z6016,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z7295 u28 28) u92 92),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3539⟩,⟨⟨(R u79 Z656 79),(R Z5157 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u98 Z1859 98),Z6584,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u127 Z2841 127),(R Z7841 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5396 u86 86) u103 103),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z6828 u28 28) u92 92),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R Z3095 u28 28),Z4322⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4821,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1282,Z5777,Z1282,Z1282⟩,⟨(R u48 Z2360 48),Z7161,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z447 65),(R Z4992 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6108,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2665 20),(R (R Z7426 u28 28) u92 92),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3617⟩,⟨⟨Z706,Z5184,Z706,Z706⟩,⟨(R u40 Z1926 40),Z6696,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u113 Z2943 113),Z3874⟩,⟨⟨(R u20 Z923 20),(R Z5457 u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2203,(R Z6881 u116 116),Z2203,Z2203⟩,(R u63 Z3140 63),Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4466,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,(R Z5535 u106 106),Z963,Z963⟩,⟨Z2218,Z6901,Z2218,Z2218⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z227 65),Z4837,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1288,(R Z5793 u103 103),Z1288,Z1288⟩,⟨Z2366,Z7173,Z2366,Z2366⟩,Z3318⟩,⟨⟨Z459,(R (R Z5005 u76 76) u106 106),Z459,Z459⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z6148,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2706 49),(R (R Z7433 u28 28) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨(R u94 Z716 94),(R Z5330 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u40 Z1938 40),Z6716,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u113 Z2955 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4642 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R Z5565 u103 103),Z1063,Z1063⟩,⟨(R u48 Z2249 48),(R (R Z6959 u28 28) u92 92),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u94 Z3212 94)⟩,⟨⟨Z272,Z4874,Z272,Z272⟩,⟨(R Z1338 u92 92),(R Z5825 u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7230 u28 28) u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3420⟩,⟨⟨Z512,(R (R Z5034 u76 76) u103 103),Z512,Z512⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6232,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2766,(R (R Z7655 u28 28) u92 92),Z2766,Z2766⟩,Z3706⟩,⟨⟨(R u79 Z750 79),(R Z5360 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1984 40),Z6751,(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3004,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4745 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),Z5711,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7034 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z317 15),Z4897,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1479 94),Z5922,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7281,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3493⟩,⟨⟨(R Z590 u28 28),Z5091,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u40 Z1825 40),(R (R Z6464 u28 28) u92 92),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2800,(R (R Z7683 u28 28) u92 92),Z2800,Z2800⟩,Z3767⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5383 u86 86) u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2093,(R Z6790 u116 116),Z2093,Z2093⟩,(R u127 Z3049 127),(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4790 u86 86),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5754 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2344,(R (R Z7095 u28 28) u92 92),Z2344,Z2344⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1542 94),Z6036,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2607 49),(R (R Z7337 u28 28) u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3572⟩,⟨⟨Z669,Z5164,Z669,Z669⟩,⟨Z1894,Z6612,Z1894,Z1894⟩,⟨(R u40 Z2871 40),Z7851,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3842⟩,⟨⟨(R u20 Z875 20),(R (R Z5402 u86 86) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2142,Z6861,Z2142,Z2142⟩,(R Z3118 u116 116),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4522 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5545,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2230,Z6912,Z2230,Z2230⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z239 65),Z4849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,(R Z5799 u106 106),Z1308,Z1308⟩,⟨Z2384,(R (R Z7190 u28 28) u92 92),Z2384,Z2384⟩,Z3325⟩,⟨⟨Z475,(R (R Z5014 u76 76) u106 106),Z475,Z475⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6168,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2731 113),(R Z7476 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3651⟩,⟨⟨(R u15 Z727 15),(R Z5338 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u98 Z1955 98),Z6725,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2968,(R Z3943 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4661 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u86 86),Z5579,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 Z2254 48),(R (R Z6978 u28 28) u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3217⟩,⟨⟨Z284,(R Z4878 u103 103),Z284,Z284⟩,⟨Z1381,(R Z5836 u103 103),Z1381,Z1381⟩,⟨(R u49 Z2521 49),(R (R (R Z7235 u28 28) u92 92) u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3451⟩,⟨⟨(R u15 Z531 15),(R (R Z5040 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1786,Z6280,Z1786,Z1786⟩,⟨Z2774,(R (R Z7662 u28 28) u92 92),Z2774,Z2774⟩,Z3719⟩,⟨⟨(R u79 Z754 79),(R (R Z5366 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6758,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3013,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4752 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R (R Z5725 u103 103) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2300,Z7045,Z2300,Z2300⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z4905 u76 76) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1483 94),Z5968,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2545 49),Z7285,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3510⟩,⟨⟨(R u15 Z622 15),(R Z5140 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1835 40),(R (R Z6480 u28 28) u92 92),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2804 u86 86),(R (R Z7687 u28 28) u92 92),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3794⟩,⟨⟨(R u79 Z792 79),(R Z5388 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2108,(R (R Z6820 u28 28) u92 92),Z2108,Z2108⟩,(R u127 Z3057 127),(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4797 u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1242,(R Z5762 u103 103),Z1242,Z1242⟩,⟨(R u48 Z2349 48),(R (R Z7114 u28 28) u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z415 1),(R Z4969 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6080,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2634 113),(R (R Z7341 u28 28) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3594⟩,⟨⟨(R Z692 u30 30),(R Z5169 u103 103),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1907,Z6656,Z1907,Z1907⟩,(R (R Z2906 u104 104) u116 116),Z3860⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5409 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2149,Z6873,Z2149,Z2149⟩,(R (R Z3122 u92 92) u116 116),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4593 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R Z5552 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2240,Z6916,Z2240,Z2240⟩,(R Z3199 u30 30)⟩,⟨⟨Z259,Z4858,Z259,Z259⟩,⟨(R u94 Z1321 94),Z5808,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7197,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3372⟩,⟨⟨Z491,(R Z5020 u76 76),Z491,Z491⟩,⟨(R u98 Z1750 98),(R (R Z6186 u28 28) u92 92),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2739 113),(R Z7486 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩,⟨⟨(R u79 Z742 79),(R Z5343 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1960,Z6730,Z1960,Z1960⟩,Z2981,Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4698,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1086,(R Z5631 u103 103),Z1086,Z1086⟩,⟨Z2258,(R Z7006 u116 116),Z2258,Z2258⟩,(R u94 Z3222 94)⟩,⟨⟨(R Z294 u86 86),(R Z4883 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1389 u92 92),(R Z5841 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2527 113),Z7261,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨(R u79 Z556 79),(R Z5054 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1800,Z6320,Z1800,Z1800⟩,⟨Z2779,(R (R Z7673 u28 28) u92 92),Z2779,Z2779⟩,Z3758⟩,⟨⟨(R u15 Z759 15),(R Z5371 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6763,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,(R Z3017 u106 106),Z4130⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4761 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1216 88),(R Z5732 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2319 u47 47),Z7052,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3258 127)⟩,⟨⟨Z353,(R Z4919 u76 76),Z353,Z353⟩,⟨(R u94 Z1527 94),Z6000,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2572 113),(R Z7290 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3528⟩,⟨⟨(R u79 Z646 79),Z5146,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u98 Z1846 98),(R (R Z6492 u28 28) u92 92),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u63 Z2826 63),(R Z7815 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5392 u86 86) u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z6825 u28 28) u92 92),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3071,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4816,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1265,(R Z5771 u106 106),Z1265,Z1265⟩,⟨Z2355,(R Z7149 u116 116),Z2355,Z2355⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z440 65),(R Z4977 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6096,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2654 20),(R Z7392 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3614⟩,⟨⟨(R Z697 u30 30),(R Z5176 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1922 u97 97),Z6676,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u49 Z2927 49),Z3866⟩,⟨⟨(R Z915 u86 86),(R Z5416 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2159,(R Z6878 u116 116),Z2159,Z2159⟩,(R u63 Z3127 63),Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4626 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5559 u103 103) u106 106),Z1025,Z1025⟩,⟨Z2245,Z6937,Z2245,Z2245⟩,(R Z3203 u30 30)⟩,⟨⟨Z267,Z4867,Z267,Z267⟩,⟨(R u94 Z1331 94),(R (R Z5818 u103 103) u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7215 u28 28) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3395⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5027 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6212,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨Z2750,(R (R Z7576 u28 28) u92 92),Z2750,Z2750⟩,Z3691⟩,⟨⟨(R u79 Z746 79),(R Z5350 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1970,Z6742,Z1970,Z1970⟩,Z2992,Z4030⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4740 u76 76),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1129,(R (R Z5680 u103 103) u106 106),Z1129,Z1129⟩,⟨Z2262,(R Z7028 u116 116),Z2262,Z2262⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z298 u86 86),(R Z4888 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1447,(R Z5850 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z7270,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨Z580,(R (R Z5081 u86 86) u106 106),Z580,Z580⟩,⟨(R Z1815 u97 97),Z6420,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2790,(R (R (R Z7679 u28 28) u92 92) u116 116),Z2790,Z2790⟩,Z3762⟩,⟨⟨(R u15 Z763 15),(R (R Z5375 u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6777,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R u63 Z3024 63),Z4178⟩⟩,⟨⟨⟨Z139,(R Z4785 u86 86),Z139,Z139⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5737 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2329,(R (R Z7070 u28 28) u92 92),Z2329,Z2329⟩,(R u127 Z3263 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z4941 u76 76) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1533 94),(R Z6018 u116 116),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2576 113),(R Z7304 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3540⟩,⟨⟨(R u79 Z657 79),(R Z5158 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6588,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z7842,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5397 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2135 u97 97),Z6850,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3096 u28 28),Z4326⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,Z5786,Z1283,Z1283⟩,⟨(R u48 Z2361 48),Z7162,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z449 65),(R Z5000 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6112,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2666 20),(R (R Z7429 u28 28) u92 92),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3618⟩,⟨⟨(R u94 Z707 94),Z5186,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u40 Z1927 40),Z6700,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u113 Z2946 113),Z3875⟩,⟨⟨(R u20 Z924 20),(R Z5473 u103 103),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2204,(R Z6882 u116 116),Z2204,Z2204⟩,(R u127 Z3151 127),(R Z4438 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5540,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2219,(R (R Z6905 u28 28) u92 92),Z2219,Z2219⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z232 65),(R Z4841 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z5794 u103 103),Z1296,Z1296⟩,⟨Z2367,(R (R Z7176 u28 28) u92 92),Z2367,Z2367⟩,Z3320⟩,⟨⟨Z460,(R Z5009 u76 76),Z460,Z460⟩,⟨(R (R Z1629 u28 28) u30 30),Z6152,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2707 49),(R Z7458 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3645⟩,⟨⟨(R u94 Z717 94),(R (R Z5333 u86 86) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u40 Z1939 40),(R (R Z6719 u28 28) u92 92),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u113 Z2956 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4646 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R Z5567 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2251,(R (R Z6973 u28 28) u92 92),Z2251,Z2251⟩,(R u94 Z3213 94)⟩,⟨⟨Z275,Z4875,Z275,Z275⟩,⟨(R Z1363 u28 28),(R Z5829 u103 103),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2510 49),(R (R Z7232 u28 28) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3433⟩,⟨⟨(R u15 Z517 15),(R (R Z5035 u76 76) u103 103),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,(R (R Z6246 u28 28) u92 92),Z1765,Z1765⟩,⟨Z2768,(R (R (R Z7657 u28 28) u92 92) u116 116),Z2768,Z2768⟩,Z3710⟩,⟨⟨(R u79 Z751 79),(R Z5363 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z6752 u28 28) u92 92),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z3006,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4748 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),Z5714,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7035 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z320 15),Z4901,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1480 94),Z5956,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,Z7282,Z2541,Z2541⟩,Z3495⟩,⟨⟨(R Z591 u28 28),Z5112,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1826,(R (R Z6472 u28 28) u92 92),Z1826,Z1826⟩,⟨(R Z2801 u86 86),(R (R Z7684 u28 28) u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3771⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5384 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2095,Z6791,Z2095,Z2095⟩,(R u127 Z3050 127),(R Z4270 u86 86)⟩⟩,⟨⟨⟨Z163,(R (R Z4791 u86 86) u103 103),Z163,Z163⟩,⟨Z1235,Z5758,Z1235,Z1235⟩,⟨Z2345,(R (R Z7110 u28 28) u92 92),Z2345,Z2345⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z4946 u76 76) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1545 94),(R (R Z6056 u28 28) u92 92),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2610 49),(R (R Z7338 u28 28) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨Z671,(R (R Z5165 u103 103) u106 106),Z671,Z671⟩,⟨Z1896,Z6616,Z1896,Z1896⟩,⟨(R Z2881 u24 24),(R Z7852 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3847⟩,⟨⟨(R u20 Z878 20),(R Z5403 u86 86),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2143,Z6870,Z2143,Z2143⟩,(R (R Z3119 u92 92) u116 116),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4526 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5548,Z969,Z969⟩,⟨Z2236,Z6913,Z2236,Z2236⟩,Z3175⟩,⟨⟨Z244,(R Z4851 u103 103),Z244,Z244⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5801 u106 106),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2394,Z7193,Z2394,Z2394⟩,Z3326⟩,⟨⟨Z478,(R Z5015 u76 76),Z478,Z478⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z7481,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u15 Z731 15),(R Z5339 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u98 Z1956 98),Z6727,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2971,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4662 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,Z5584,Z1075,Z1075⟩,⟨(R u48 Z2255 48),(R (R (R Z6979 u28 28) u92 92) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u94 Z3218 94)⟩,⟨⟨Z286,(R Z4880 u103 103),Z286,Z286⟩,⟨Z1382,(R Z5837 u103 103),Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R (R Z7236 u28 28) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨(R u79 Z550 79),(R Z5044 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1788,Z6288,Z1788,Z1788⟩,⟨Z2776,(R (R (R Z7664 u28 28) u92 92) u116 116),Z2776,Z2776⟩,Z3735⟩,⟨⟨(R u79 Z755 79),(R Z5367 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6760,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,(R Z3014 u106 106),(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5729 u103 103),Z1167,Z1167⟩,⟨Z2301,Z7047,Z2301,Z2301⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z340 79),(R Z4910 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1490,(R (R Z5982 u28 28) u92 92),Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R Z7287 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u15 Z630 15),(R Z5141 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u40 Z1836 40),(R (R (R Z6482 u28 28) u92 92) u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2805 u86 86),(R Z7784 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3795⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5389 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2121,(R (R Z6821 u28 28) u92 92),Z2121,Z2121⟩,(R u127 Z3061 127),(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4798 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1259,(R Z5765 u103 103),Z1259,Z1259⟩,⟨(R u48 Z2350 48),(R (R (R Z7115 u28 28) u92 92) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4972 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6084,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2635 113),(R (R Z7342 u28 28) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨(R Z694 u30 30),(R Z5171 u103 103),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1918 u97 97) u103 103),Z6660,(R (R Z1918 u97 97) u103 103),(R (R Z1918 u97 97) u103 103)⟩,Z2912,Z3861⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5410 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2152,Z6874,Z2152,Z2152⟩,(R (R Z3123 u92 92) u116 116),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),Z5554,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2241,Z6917,Z2241,Z2241⟩,(R Z3200 u30 30)⟩,⟨⟨Z261,Z4859,Z261,Z261⟩,⟨Z1322,Z5810,Z1322,Z1322⟩,⟨(R Z2399 u106 106),Z7198,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3375⟩,⟨⟨Z502,(R (R Z5021 u76 76) u103 103),Z502,Z502⟩,⟨(R u98 Z1751 98),(R (R Z6188 u28 28) u92 92),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2743 113),(R (R Z7573 u28 28) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩,⟨⟨(R u79 Z743 79),(R (R Z5344 u86 86) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 Z1967 98),Z6731,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2984,Z4014⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4726,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1095,(R Z5635 u106 106),Z1095,Z1095⟩,⟨(R u48 Z2259 48),Z7007,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u94 Z3223 94)⟩,⟨⟨Z295,(R Z4884 u106 106),Z295,Z295⟩,⟨(R Z1390 u92 92),(R Z5844 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2529 113),(R Z7262 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R u79 Z557 79),(R Z5056 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6332,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2781,(R (R Z7674 u28 28) u92 92),Z2781,Z2781⟩,Z3759⟩,⟨⟨(R u15 Z760 15),(R Z5372 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z6767 u28 28) u92 92),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,Z3018,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),(R Z5733 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2326,(R (R Z7056 u28 28) u92 92),Z2326,Z2326⟩,(R u127 Z3259 127)⟩,⟨⟨(R u40 Z366 40),(R Z4920 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u94 Z1529 94),Z6008,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7291 u116 116),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3534⟩,⟨⟨(R u79 Z647 79),Z5152,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u98 Z1848 98),Z6572,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2834 127),Z7817,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5394 u86 86) u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R (R Z6826 u28 28) u92 92) u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3085,Z4314⟩⟩,⟨⟨⟨Z194,(R Z4818 u103 103),Z194,Z194⟩,⟨Z1273,(R Z5772 u106 106),Z1273,Z1273⟩,⟨Z2358,Z7150,Z2358,Z2358⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z441 65),(R Z4978 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6100,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2656 20),(R Z7395 u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3615⟩,⟨⟨(R u94 Z703 94),(R Z5177 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1923 u97 97) u103 103),Z6684,(R (R Z1923 u97 97) u103 103),(R (R Z1923 u97 97) u103 103)⟩,(R u49 Z2932 49),Z3868⟩,⟨⟨Z917,(R Z5417 u86 86),Z917,Z917⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,(R u63 Z3128 63),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4630 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5561 u103 103),Z1038,Z1038⟩,⟨Z2246,Z6941,Z2246,Z2246⟩,Z3208⟩,⟨⟨Z268,(R Z4868 u103 103),Z268,Z268⟩,⟨(R u94 Z1332 94),(R (R Z5820 u103 103) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z7219,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3397⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5029 u76 76) u103 103) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z6216,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨Z2753,(R (R Z7577 u28 28) u92 92),Z2753,Z2753⟩,Z3697⟩,⟨⟨(R u79 Z747 79),(R Z5351 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1974 u104 104),Z6744,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2995,Z4038⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4742 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1150 u24 24),(R Z5690 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2276,Z7029,Z2276,Z2276⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z299 u86 86),Z4891,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1470 u30 30),(R Z5851 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),Z7271,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R Z586 u28 28),(R Z5083 u86 86),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6444,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2791,(R (R Z7680 u28 28) u92 92),Z2791,Z2791⟩,Z3763⟩,⟨⟨(R u15 Z764 15),(R Z5379 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2053 40),(R (R Z6781 u28 28) u92 92),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u63 Z3025 63),(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4786 u86 86),Z141,Z141⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5750,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2339,Z7074,Z2339,Z2339⟩,Z3264⟩,⟨⟨Z390,(R (R Z4942 u76 76) u86 86),Z390,Z390⟩,⟨(R u94 Z1536 94),Z6024,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 (R u98 Z2577 98) 113),(R (R Z7320 u28 28) u92 92),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3542⟩,⟨⟨(R u79 Z658 79),Z5159,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6596,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7843 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5398 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2137,(R Z6853 u116 116),Z2137,Z2137⟩,(R Z3097 u28 28),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4824,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1285,Z5787,Z1285,Z1285⟩,⟨(R u48 Z2362 48),Z7163,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z450 65),(R Z5002 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6124 u28 28) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2667 20),(R (R Z7430 u28 28) u92 92),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3619⟩,⟨⟨(R u94 Z709 94),(R Z5318 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u40 Z1928 40),Z6712,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u113 Z2947 113),Z3878⟩,⟨⟨Z943,(R (R Z5481 u103 103) u106 106),Z943,Z943⟩,⟨(R Z2212 u47 47),Z6883,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3152 127),(R Z4442 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4478,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z965 u84 84),(R Z5543 u103 103),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2225,Z6908,Z2225,Z2225⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z237 65),(R Z4842 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,(R Z5795 u103 103),Z1297,Z1297⟩,⟨Z2382,Z7184,Z2382,Z2382⟩,Z3321⟩,⟨⟨Z471,(R Z5010 u76 76),Z471,Z471⟩,⟨(R (R Z1630 u24 24) u30 30),Z6156,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z7459,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨Z719,(R Z5335 u86 86),Z719,Z719⟩,⟨(R u40 Z1940 40),Z6722,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u113 Z2958 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4650 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R Z5569 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2252,(R (R Z6974 u28 28) u92 92),Z2252,Z2252⟩,Z3214⟩,⟨⟨Z277,(R (R Z4876 u103 103) u106 106),Z277,Z277⟩,⟨(R Z1364 u28 28),(R Z5831 u103 103),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2515 49),(R (R Z7233 u28 28) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u15 Z518 15),(R (R Z5036 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1774,(R (R Z6248 u28 28) u92 92),Z1774,Z1774⟩,⟨Z2769,(R (R Z7658 u28 28) u92 92),Z2769,Z2769⟩,Z3716⟩,⟨⟨(R u79 Z752 79),(R Z5364 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2034 40),Z6755,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3009,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4749 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5718 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7038,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z328 79),Z4902,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1481 94),Z5960,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2542 49),Z7283,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3496⟩,⟨⟨Z618,Z5113,Z618,Z618⟩,⟨Z1827,(R (R Z6474 u28 28) u92 92),Z1827,Z1827⟩,⟨(R Z2802 u86 86),(R (R (R Z7685 u28 28) u92 92) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3773⟩,⟨⟨(R u79 Z786 79),(R Z5385 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2096,(R (R Z6806 u28 28) u92 92),Z2096,Z2096⟩,(R u127 Z3051 127),(R Z4278 u86 86)⟩⟩,⟨⟨⟨Z174,(R (R Z4792 u86 86) u106 106),Z174,Z174⟩,⟨Z1236,Z5759,Z1236,Z1236⟩,⟨Z2347,(R (R Z7112 u28 28) u92 92),Z2347,Z2347⟩,(R u63 Z3269 63)⟩,⟨⟨Z406,(R (R Z4949 u76 76) u86 86),Z406,Z406⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6068,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2632 113),(R (R Z7339 u28 28) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨Z678,(R Z5166 u103 103),Z678,Z678⟩,⟨Z1905,Z6624,Z1905,Z1905⟩,(R u88 Z2889 88),Z3854⟩,⟨⟨(R u20 Z879 20),(R Z5405 u86 86),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2146,(R Z6871 u116 116),Z2146,Z2146⟩,(R Z3120 u92 92),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z5549,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2237,(R Z6914 u116 116),Z2237,Z2237⟩,Z3177⟩,⟨⟨Z247,(R Z4852 u106 106),Z247,Z247⟩,⟨(R u94 Z1319 94),Z5804,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7194,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3327⟩,⟨⟨Z483,(R Z5018 u76 76),Z483,Z483⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z7484,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨(R u15 Z732 15),(R Z5341 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u98 Z1957 98),(R Z6728 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2977,Z3990⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4666 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5586,Z1082,Z1082⟩,⟨Z2256,(R (R Z6980 u28 28) u92 92),Z2256,Z2256⟩,(R u94 Z3219 94)⟩,⟨⟨Z288,(R Z4881 u103 103),Z288,Z288⟩,⟨Z1387,(R Z5838 u106 106),Z1387,Z1387⟩,⟨(R u113 Z2525 113),(R (R Z7237 u28 28) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3454⟩,⟨⟨(R u79 Z551 79),(R Z5045 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,Z6292,Z1789,Z1789⟩,⟨Z2777,(R (R Z7665 u28 28) u92 92),Z2777,Z2777⟩,Z3739⟩,⟨⟨(R u79 Z757 79),(R Z5368 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z2040 40),(R Z6761 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R Z3015 u106 106),(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,(R Z5730 u103 103),Z1174,Z1174⟩,⟨Z2302,Z7049,Z2302,Z2302⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z343 79),(R Z4916 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1492,(R (R Z5984 u28 28) u92 92),Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z7288,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524⟩,⟨⟨(R u15 Z634 15),Z5143,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1837 40),(R (R (R Z6484 u28 28) u92 92) u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2806,(R Z7794 u116 116),Z2806,Z2806⟩,Z3810⟩,⟨⟨Z811,(R (R (R Z5390 u86 86) u103 103) u106 106),Z811,Z811⟩,⟨Z2122,(R (R Z6823 u28 28) u92 92),Z2122,Z2122⟩,(R u127 Z3062 127),(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4804,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1262,(R Z5767 u103 103),Z1262,Z1262⟩,⟨(R u48 Z2351 48),(R (R Z7116 u28 28) u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z434 65),(R Z4973 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6088,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2636 113),Z7368,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩,⟨⟨(R Z695 u30 30),(R Z5173 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1919 u97 97) u103 103),Z6668,(R (R Z1919 u97 97) u103 103),(R (R Z1919 u97 97) u103 103)⟩,(R u49 Z2920 49),Z3863⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5411 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2155,(R Z6875 u116 116),Z2155,Z2155⟩,Z3124,(R Z4390 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4622 u103 103) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5556,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2242,(R (R Z6920 u28 28) u92 92),Z2242,Z2242⟩,(R Z3201 u30 30)⟩,⟨⟨Z263,(R Z4860 u103 103),Z263,Z263⟩,⟨Z1323,Z5814,Z1323,Z1323⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7199 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3378⟩,⟨⟨(R Z506 u76 76),(R Z5023 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u98 Z1754 98),Z6200,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2744 113),(R (R Z7574 u28 28) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩,⟨⟨(R u79 Z744 79),(R (R Z5345 u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u98 Z1968 98),Z6735,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2989,(R Z4018 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4733 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5660,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u48 Z2260 48),(R Z7013 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3224⟩,⟨⟨(R Z296 u86 86),(R Z4886 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1392 u92 92),(R Z5845 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2530 113),Z7263,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R Z562 u76 76),(R Z5074 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6344,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2782,(R (R (R Z7675 u28 28) u92 92) u116 116),Z2782,Z2782⟩,Z3760⟩,⟨⟨(R u15 Z761 15),(R Z5373 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6773,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,(R u63 Z3019 63),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z5735 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2327,Z7064,Z2327,Z2327⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z4938 u76 76) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1530 94),Z6012,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2574 113),Z7292,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3536⟩,⟨⟨(R u79 Z648 79),Z5154,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1853,Z6580,Z1853,Z1853⟩,⟨(R u127 Z2837 127),(R Z7840 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5395 u86 86) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z6827 u28 28) u92 92),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R Z3094 u28 28),Z4318⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4819 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,Z5776,Z1274,Z1274⟩,⟨(R u48 Z2359 48),(R Z7160 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z446 65),(R Z4981 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6104,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2660 20),(R (R Z7425 u28 28) u92 92),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3616⟩,⟨⟨(R u94 Z705 94),Z5178,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1924,Z6688,Z1924,Z1924⟩,(R u113 Z2940 113),Z3873⟩,⟨⟨(R u20 Z922 20),Z5429,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2191,Z6880,Z2191,Z2191⟩,(R u63 Z3138 63),Z4422⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4637 u103 103),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1046,(R Z5563 u103 103),Z1046,Z1046⟩,⟨(R u48 Z2247 48),Z6942,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u94 Z3210 94)⟩,⟨⟨Z269,(R Z4869 u106 106),Z269,Z269⟩,⟨(R u94 Z1333 94),(R (R Z5821 u103 103) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z7224 u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3417⟩,⟨⟨(R Z510 u106 106),(R (R Z5030 u76 76) u103 103),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6220,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2757,(R Z7631 u116 116),Z2757,Z2757⟩,Z3703⟩,⟨⟨(R u79 Z748 79),(R Z5352 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1978 40),Z6747,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z2998,Z4042⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4743 u76 76) u103 103),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1153 u24 24),(R Z5691 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z7032,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z300,Z4892,Z300,Z300⟩,⟨(R Z1471 u30 30),(R Z5852 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2536 113),Z7279,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨(R Z588 u28 28),(R Z5085 u86 86),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1818,Z6448,Z1818,Z1818⟩,⟨Z2793,(R (R Z7681 u28 28) u92 92),Z2793,Z2793⟩,Z3764⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5380 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2083,Z6784,Z2083,Z2083⟩,(R u63 Z3037 63),(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4788 u86 86),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5751,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2342,Z7078,Z2342,Z2342⟩,(R u63 Z3265 63)⟩,⟨⟨(R u88 Z391 88),(R (R Z4943 u76 76) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1538 94),Z6028,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2597 49),(R (R Z7334 u28 28) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3553⟩,⟨⟨(R u79 Z659 79),Z5160,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1880,Z6600,Z1880,Z1880⟩,⟨(R Z2855 u103 103),(R Z7846 u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2139,Z6854,Z2139,Z2139⟩,Z3100,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4825,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1286,(R (R Z5789 u103 103) u106 106),Z1286,Z1286⟩,⟨(R u48 Z2363 48),(R Z7167 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u65 Z452 65),(R Z5003 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6136,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2668,(R (R (R Z7431 u28 28) u92 92) u116 116),Z2668,Z2668⟩,Z3620⟩,⟨⟨(R u94 Z711 94),(R Z5325 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1933,Z6713,Z1933,Z1933⟩,(R u113 Z2952 113),Z3879⟩,⟨⟨Z960,(R Z5491 u106 106),Z960,Z960⟩,⟨(R Z2214 u47 47),Z6884,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3153 127),Z4446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23592 ok23592)
