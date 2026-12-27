import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 103914654638221) (lf 9664102416) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543813) (lf 14966390792) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860028488) (lf 107762072190996) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9740205143286557491204) (lf 3162451) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 138548666662936) (lf 15503581351) (lf 15503581351)) (node (lf 15906463941) (lf 14966898758) (lf 15906463941) (lf 15906463941)) (node (lf 16175194349) (lf 107764085456946) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 1089973376418857106) (lf 837769590141796404) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 990902975072010314) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 972885282792177702) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 8560136001704948105224) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8560235113882099269700) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335431) (lf 3440943) (lf 1335431) (lf 1335431)) (node (lf 221207) (lf 9664364560) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 765688908842614796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266891) (lf 945837291111645204) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033385995) (lf 3539291) (lf 5033385995) (lf 5033385995)) (node (lf 837765199679471754) (lf 9297996768450533867548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 43435743043599) (lf 15839256684) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 15570108472) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508531) (lf 1116998268757737524) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 1062977062656868447) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 118759872757816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307280490633) (lf 1080973874818842696) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389140541) (lf 9150666030031676768320) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 118756383555592) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1044953874094161990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 1826971) (lf 6715398552731947221016) (lf 1826971) (lf 1826971)) (node (lf 15638012103) (lf 1004400583371014164) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 8560181044298291658772) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940491) (lf 3285391) (lf 9731940491) (lf 9731940491)) (node (lf 11745452199) (lf 1134992876326518812) (lf 11745452199) (lf 11745452199)) (node (lf 1974473) (lf 14496292920) (lf 1974473) (lf 1974473)) (node (lf 8121147507) (lf 120959433146436) (lf 8121147507) (lf 8121147507))) (node (node (lf 29138736029701) (lf 1116999920441557020) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772813337) (lf 16107044916) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978123) (lf 8117233999950018412552) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653501) (lf 108859436351544) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 111060070252556) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1044950570056351826) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 12953329817) (lf 102264782405656) (lf 12953329817) (lf 12953329817)) (node (lf 58829979639883) (lf 11140849702) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 14496874534) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3473785) (lf 13892722831) (lf 13892722831)) (node (lf 131954281660560) (lf 7379562416274619760686) (lf 131954281660560) (lf 131954281660560)) (node (lf 981902380672499858) (lf 1062957271447494724) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393833) (lf 14765719644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85772108734596) (lf 548916) (lf 85772108734596) (lf 85772108734596)) (node (lf 67623924949035) (lf 136351656640566) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 6272640657369000624136) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 8117459208518689669180) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 131956025983066) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 846753703544717324) (lf 15638257831) (lf 15638257831)) (lf 3277077)))) (node (node (node (node (lf 548869) (lf 3162407) (lf 548869) (lf 548869)) (node (lf 121508719730837) (lf 9150404794865009737744) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687948871) (lf 909801897895477256) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 120956211920916) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004103) (lf 3342675) (lf 13490004103) (lf 13490004103)) (node (lf 1368201) (lf 95667980976156) (lf 1368201) (lf 1368201)) (node (lf 1810629) (lf 14094426194) (lf 1810629) (lf 1810629)) (node (lf 16175177961) (lf 14496972850) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864371) (lf 12214255668) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 990907373118521426) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332411) (lf 801734195918815274) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 1116994973108994106) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 9298059838636526469184) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 8117450172732132589576) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1062968272469459012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 778263) (lf 131951059927056) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 909804096918732812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 7231970434992514236436) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 9150449837458353291292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 950367) (lf 16040714443) (lf 16040714443)) (node (lf 68727329415221) (lf 108864268189756) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161191059) (lf 864780748853870616) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1080973869248479284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 6272523563778688778248) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926889558125) (lf 103361878130744) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 972865490711134356) (lf 117660831105108) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 68723570810909) (lf 981894675970031688) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 1044909888126124040) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 8707908146763358076998) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 1564815) (lf 864774695634239512) (lf 1564815) (lf 1564815)) (node (lf 14564270277) (lf 1004411578487455764) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091621) (lf 945837293393559572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246853) (lf 3457393) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 131955221397648) (lf 891817742196850748) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986667575) (lf 14497136710) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 107214061338670) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 7600923349557583544374) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 97865662087176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910140) (lf 115456506216504) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 138552290541646) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 129756868542572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 9150449835259330035736) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 14966669354) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 11408965674) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3219847) (lf 13892706439) (lf 13892706439)) (node (lf 32439150206995) (lf 109962840309806) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995625029) (lf 945864779774967878) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 127558113624156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 138551552344116) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 864793388674187322) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 846751500763332616) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 1062968271932588092) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 7084234350616960499728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 138554572243056) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927)) (lf 3424537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 105562780467216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 118756383383560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081641) (lf 7231871355800711905300) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268844169) (lf 3408215) (lf 10268844169) (lf 10268844169)) (node (lf 15570616456) (lf 1080949679992504348) (lf 15570616456) (lf 15570616456)) (node (lf 1810573) (lf 1769567) (lf 1810573) (lf 1810573)) (node (lf 2105585) (lf 11946328114) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 878304191582781456) (lf 1319057) (lf 1319057)) (node (lf 33538930286613) (lf 900822184887795764) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 122609640308818) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 8560172049193664806954) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 12885426211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1116998268757901376) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 8117459179931387346952) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 8707908145663846449220) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 1319067) (lf 9298275985030361579536) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 990868890211549196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 7305793440084505690132) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 7315365901) (lf 7896107269240841109532) (lf 7315365901) (lf 7315365901)) (node (lf 16040714383) (lf 122606687518758) (lf 16040714383) (lf 16040714383)) (node (lf 68727329169461) (lf 120958896275516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 819744752848519196) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418967) (lf 1080977167783411764) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374549144) (lf 7305541231908302716936) (lf 119311374549144) (lf 119311374549144)) (node (lf 114852675792889672658419804) (lf 990899676335603768) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 1597524) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1135017065582329928) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 666609718449569804) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 945866980207509578) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 4362346525) (lf 1080947480969248792) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 1004418175557320724) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 990873289667346452) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3178869) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971407) (lf 819750793317351470) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 909834883244310596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 14497169482) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237060) (lf 107214597963828) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 9150449851752004452406) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139035) (lf 108860778528776) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060608667254972) (lf 120954064437304) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14698373275) (lf 16107462768) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 1135026961187029076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 801717707270930444) (lf 7047274567) (lf 7047274567)) (lf 3375377))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1826872) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 115460130095146) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319406406267060242) (lf 11677630510) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 46734814781461) (lf 990900776048754758) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 15570206824) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838921751) (lf 900819991971561526) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 109963645616186) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 118756383064072) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 972886384317087812) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 7084252365015470014480) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1826879) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 945832895347048460) (lf 66528037642343) (lf 66528037642343)) (lf 3375389)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 270363) (lf 109960827043856) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 1004384090159480844) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 7748434233061047418900) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 7181131819) (lf 8855256896282189807644) (lf 7181131819) (lf 7181131819)) (node (lf 15906611341) (lf 14967079004) (lf 15906611341) (lf 15906611341)) (node (lf 8255332403) (lf 13556596792) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 900825483422728244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 129757339123820) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 990889780730855474) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280507029) (lf 1135012670153392192) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 119859653066816) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 8117513223126915891208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 8117513257211776352326) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 1826977) (lf 85772107743256) (lf 1826977) (lf 1826977)) (node (lf 119310502125765) (lf 12819005460) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 8117450179329202356244) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 3178857) (lf 1140957195) (lf 1140957195)) (node (lf 11142112669538808283150) (lf 113260167282716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1974479) (lf 105015977410616) (lf 1974479) (lf 1974479)) (node (lf 112434528969722038816768052) (lf 108864805060676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29138736029715) (lf 900805692213190684) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989974220161174) (lf 138546787287092) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354006106264) (lf 6936642379230459625480) (lf 136354006106264) (lf 136354006106264)) (node (lf 114852565098911132447113276) (lf 945864778902454328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107144219) (lf 138551552344148) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 136352864600136) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 9395699724) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1062968273408983122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 4764917767) (lf 4764917767)) (node (lf 10805813401) (lf 7600878297068635340824) (lf 10805813401) (lf 10805813401)) (node (lf 15638012041) (lf 1062930883168428052) (lf 15638012041) (lf 15638012041)) (node (lf 7449960527) (lf 11140530214) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723143) (lf 3375481) (lf 5301723143) (lf 5301723143)) (node (lf 1974447) (lf 1080959575597154350) (lf 1974447) (lf 1974447)) (node (lf 133605361377491) (lf 118760409915460) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 120960372670546) (lf 16577781943) (lf 16577781943))) (node (node (lf 702645114753925252) (lf 117660831105076) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511308769138242387992) (lf 9150512902146787754038) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 8191345281055680184474) (lf 120955406614536) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 8560172059089269456956) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521677) (lf 16644595832) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 1117024657037197396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 990868890009927692) (lf 6912794663) (lf 6912794663)) (lf 3490065))) (node (node (node (lf 40133315338245) (lf 3359055) (lf 40133315338245) (lf 40133315338245)) (node (lf 10847144907794593103878) (lf 1134990677303263256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663173) (lf 13154115652) (lf 1663173) (lf 1663173)) (node (lf 1657395039200723052) (lf 129753781469226) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 133603213598867) (lf 131953073193006) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 945866978798223434) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477912) (lf 1062940778772758566) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429659287) (lf 13087719478) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 1116994970223018042) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 7231970428395444469768) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 891820486144081988) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 819734300642934800) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926681115941660810297348) (lf 630578720997998600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044900) (lf 93468420816916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 121508719763613) (lf 1080943082922737680) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026930679425286276) (lf 860290892048072712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 108861583835156) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9740205143287027277828) (lf 3195219) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282290311) (lf 9150666008041444212760) (lf 12282290311) (lf 12282290311)) (node (lf 13624713357) (lf 13557555274) (lf 13624713357) (lf 13624713357)) (node (lf 16175194345) (lf 108863597101106) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3506559) (lf 1187983) (lf 1187983)) (node (lf 8929061901273685835922) (lf 864791188308672564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1062960569982378058) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 882796794214907942) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 12483584058) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 8707709954294892953608) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 945863681672626244) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 221199) (lf 1134986279256752144) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 801717705861644300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 990873288056438804) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033517067) (lf 3178845) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 7379562406379015110684) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339945998) (lf 15838576735) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 15838576696) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1135012667535654964) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 129757338304620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 990895278289027128) (lf 2072701) (lf 2072701))) (node (node (lf 119307817394313) (lf 113262784577614) (lf 119307817394313) (lf 119307817394313)) (node (lf 68723839311901) (lf 9298276011418640646208) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 8560280116893024223240) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1062968272603676742) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 1237135) (lf 95667712540696) (lf 1237135) (lf 1237135)) (node (lf 13490512009) (lf 122605479067668) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314408036) (lf 972892978165727252) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3375473) (lf 10537246859) (lf 10537246859)) (node (lf 11745452175) (lf 117658213859356) (lf 11745452175) (lf 11745452175)) (node (lf 1646737) (lf 14967046200) (lf 1646737) (lf 1646737)) (node (lf 8121147479) (lf 127556503011396) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 107214061076526) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136309) (lf 16643981364) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398212635) (lf 8559955857719852957704) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224522429) (lf 990902974870536248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361547) (lf 1135024766928781398) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 115458116829196) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 1044956074325377116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 12953329809) (lf 7600923333064909127704) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 14966636582) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194287) (lf 129753513033766) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3506553) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 122608700784708) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122665) (lf 15571026024) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 1597492) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 138550679928886) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 6567806576947399835656) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 8560181066288524214332) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 5756068777307456864272) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 136354072559706) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 7305793435686459179020) (lf 16040911047) (lf 16040911047)) (lf 3293461)))) (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 121508719730829) (lf 9297978747454954586128) (lf 121508719730829) (lf 121508719730829)) (node (lf 47834057990151) (lf 1004413776705437704) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803301) (lf 127553281785876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268778629) (lf 3391829) (lf 10268778629) (lf 10268778629)) (node (lf 1908903) (lf 864776894657495068) (lf 1908903) (lf 1908903)) (node (lf 1941701) (lf 14093639762) (lf 1941701) (lf 1941701)) (node (lf 17248952557) (lf 120958225186866) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 107212047810576) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 1080963973643681844) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 1044950569250971730) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266907) (lf 7231925411090868355114) (lf 8255266907) (lf 8255266907))) (node (node (lf 84626873552489231146975240) (lf 1135009371618508858) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 113262583201856) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 118760410087492) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3195187) (lf 1335443) (lf 1335443)) (node (lf 516111) (lf 136349106503696) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 1004418175020449804) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 7305757411287486660628) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 4093992973) (lf 9298023790048298139676) (lf 4093992973) (lf 4093992973)) (node (lf 13893197967) (lf 1826932) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 111063291478076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 10939990040) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1135017065582231604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043033) (lf 630578718380752904) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329366109) (lf 891820483057057848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972861642219094152) (lf 688163) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107741) (lf 13422461000) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 1044943972986585158) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882786900221427845) (lf 3408193) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8191210140627507527822) (lf 900803493190074392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012101) (lf 909808494965243924) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 990910675210174484) (lf 16980517101) (lf 16980517101))) (node (node (lf 702640716170477700) (lf 3482023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452239) (lf 138548935098396) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 1004413780195098684) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 127556637229126) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371656237074) (lf 11678277678) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 864791189650931766) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 9127264264) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 120960775323704) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 1117012565295038554) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 14362001492) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 1044956067614490716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 13355901063) (lf 13355901063)) (node (lf 352291) (lf 9298023787849274884120) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 12819251250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 103365502009386) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 3375485) (lf 13892968591) (lf 13892968591)) (node (lf 63225878454323) (lf 9150485876150976970798) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045651) (lf 1004418178912763974) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466164280) (lf 129757136912476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 105565599039546) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287716436) (lf 882780298319167496) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105583) (lf 118759873216572) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 83572547584016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 138555109113976) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 882782500563746828) (lf 15503777959) (lf 15503777959)) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939724) (lf 9150449830861283524624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 990866691188293640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 7748380189865518874644) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490069641) (lf 3424599) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 1134992876326256668) (lf 1400875) (lf 1400875)) (node (lf 1941645) (lf 1827032) (lf 1941645) (lf 1941645)) (node (lf 1990771) (lf 12616958008) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 900827137522073616) (lf 1204243) (lf 1204243)) (node (lf 64325524332597) (lf 102260219002932) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415303) (lf 120960775348316) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 8560181056392919564330) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 12886237248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 1135012667535818816) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 8707754990291166740488) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1044942873474957380) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 1319063) (lf 702645108243398680) (lf 1319063) (lf 1319063)) (node (lf 57729259970569) (lf 1044912086343999500) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 7453367392674450538516) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3260771) (lf 13624500363) (lf 13624500363)) (node (lf 164933992415274) (lf 109961632350236) (lf 164933992415274) (lf 164933992415274)) (node (lf 131405532684431) (lf 860290894866645042) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389332) (lf 127555966140476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 878301993364799516) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 119852807913524) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006220952) (lf 8117197971152999383048) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852675792889672658419772) (lf 1044942872669356088) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378259) (lf 131954482479188) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472861) (lf 117661166649416) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 990902976481296458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 2214797329) (lf 1116976278525083672) (lf 2214797329) (lf 2214797329)) (node (lf 128106595131529) (lf 122610043224084) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 1044916485195890708) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3277173) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 900815587817979950) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1004413780731969604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 127556905664586) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 107214866432052) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511056563710617616408) (lf 900819986669961270) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 138003407855819) (lf 111059801817096) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 129750157590584) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 16107044931) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 16107044948) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 846753699786588172) (lf 7047274535) (lf 7047274535)) (lf 3408145))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 13745036271623) (lf 13745036271623)) (node (lf 1466531) (lf 9150512885654113337368) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 12819333180) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323242088) (lf 14496907306) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 18143082815497) (lf 3473789) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816619585683) (lf 1116988373153251374) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 1044943972181205062) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956185305) (lf 15838642284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268893331) (lf 900827140072210486) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 9298059835337991585850) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 990866690986672136) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 8117459212916736180292) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 122609103093823) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1044953870201847820) (lf 62129454243913) (lf 62129454243913)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 270359) (lf 9150485859658302554128) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 12818939916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 801722105317441556) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3391835) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 9150404801462079504412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970471896088716) (lf 15570821224) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7718199347) (lf 14093533240) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 10939924496) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950966136852) (lf 105558753935412) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116066455) (lf 14967046260) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 972885283597484082) (lf 16846250203) (lf 16846250203))) (node (node (lf 119307280507017) (lf 109962102210632) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738221977629) (lf 131954281152576) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 945830696323792904) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 8560235114981610897478) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3309881) (lf 4630618117) (lf 4630618117)) (node (lf 1269911) (lf 9150287705672744402968) (lf 1269911) (lf 1269911)) (node (lf 128106595147973) (lf 9932890132) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 8560172037099036901396) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957189) (lf 3211625) (lf 1140957189) (lf 1140957189)) (node (lf 11142328850567594852390) (lf 981870486714220572) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695889) (lf 107758515421240) (lf 1695889) (lf 1695889)) (node (lf 112434676543674628493180980) (lf 111063828348996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465171) (lf 107212853379100) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220062870) (lf 14362001460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 118760543928376) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127827) (lf 981902379597906006) (lf 6107127827) (lf 6107127827)) (node (lf 138551150198940) (lf 138551887888456) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 103363488743436) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 118761349611602) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 10805813393) (lf 100065759117336) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906121) (lf 1062972117538930708) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449731119) (lf 103365233573926) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3408249) (lf 5301985295) (lf 5301985295)) (node (lf 1581201) (lf 100067235512366) (lf 1581201) (lf 1581201)) (node (lf 133605092909203) (lf 122610043617348) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 127557442535506) (lf 16577650871) (lf 16577650871))) (node (node (lf 85772108734610) (lf 119859854393396) (lf 85772108734610) (lf 85772108734610)) (node (lf 1531963) (lf 12214501430) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 127552476479496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 8707746011679214305340) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 16912769148) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559201) (lf 1135043453861691476) (lf 12953559201) (lf 12953559201)) (node (lf 16040927463) (lf 1044912086343680012) (lf 16040927463) (lf 16040927463)) (lf 3522833))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 119856968712216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1810635) (lf 14966882372) (lf 1810635) (lf 1810635)) (node (lf 1657395039200723048) (lf 11409457194) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 3383707) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 837769598262853778) (lf 136351119769646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 1004418179181199434) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708339416) (lf 7231970444888118886438) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 1135009369000935482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 7305757404690416893960) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 8117477227315245695044) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 864770297587728400) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 1004384089891045384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040712) (lf 97866467393556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522845))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 103914386137229) (lf 7084369458605781860368) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 882780300131205128) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 115458653700116) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268778631) (lf 3227987) (lf 10268778631) (lf 10268778631)) (node (lf 15503646887) (lf 9298275989428408090648) (lf 15503646887) (lf 15503646887)) (node (lf 15906611403) (lf 13556768842) (lf 15906611403) (lf 15906611403)) (node (lf 1974511) (lf 111062620389426) (lf 1974511) (lf 1974511))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538930286643) (lf 900819985864507444) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 122609103437898) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 945847188998209574) (lf 8389615707) (lf 8389615707))) (node (node (lf 7896026202252887867526) (lf 13087752250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026805) (lf 109964048269376) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 7748515291257270468616) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 990910678431400004) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3506479) (lf 1204363) (lf 1204363)) (node (lf 778267) (lf 117657408552976) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 846753702135431180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 1062930883168108564) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 864776895999770652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339913230) (lf 15839518828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 950328) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 819744752580083736) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 109956800512052) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 1044938474622779448) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 720660063086346376) (lf 13825761358) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074909) (lf 8043708267617806041160) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 990866692597579784) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8560280150977884684358) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 1564823) (lf 9150368770466037219352) (lf 1564823) (lf 1564823)) (node (lf 128107668906183) (lf 882786897200971796) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 8117513229723985657876) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940485) (lf 3408241) (lf 9731940485) (lf 9731940485)) (node (lf 16040452267) (lf 119857237147676) (lf 16040452267) (lf 16040452267)) (node (lf 1974417) (lf 14966227000) (lf 1974417) (lf 1974417)) (node (lf 8121147447) (lf 129755526299716) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 878301994572759086) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 16912449588) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 666607519426314248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 990907372917112888) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 14631067738) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 14496661516) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 120960775520348) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 864779649611399312) (lf 105563317338136) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12175256455500754599946) (lf 12819185706) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 11141021734) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 32439284441139) (lf 900815588623450158) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 909835982755938374) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 15839461484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 131954482479156) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 9150666024534118629430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 7231889363602151653384) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 945859283626115132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 684626311687372816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 138553095848026) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 7748515293456293724172) (lf 16040911015) (lf 16040911015)) (lf 3326229)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 6936696433977169445004) (lf 102264245534736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 945830694914506760) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016101) (lf 129752305074196) (lf 16712016101) (lf 16712016101))) (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637733513) (lf 900805692213329948) (lf 15637733513) (lf 15637733513)) (node (lf 1613965) (lf 14966997074) (lf 1613965) (lf 1613965)) (node (lf 1974509) (lf 127555295051826) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 878301992559493136) (lf 1187981) (lf 1187981)) (node (lf 64325524299827) (lf 1116992771199516724) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 1062964968028889170) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 7305712387385840779306) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 927847087293972544) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124085) (lf 9150512907644345892928) (lf 4094124085) (lf 4094124085)) (node (lf 942181) (lf 882780301540491272) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 8560280149878373056580) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3277107) (lf 1597587) (lf 1597587)) (node (lf 778255) (lf 138548129792016) (lf 778255) (lf 778255)) (node (lf 57729259987013) (lf 118756651819020) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8560136008302017871892) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 7315365931) (lf 7600959364060951412764) (lf 7315365931) (lf 7315365931)) (node (lf 16040714439) (lf 1004413778718703654) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 115461338054716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 113255335444532) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903761928345) (lf 6936606350433440595976) (lf 136903761928345) (lf 136903761928345)) (node (lf 68727329366077) (lf 945863679390810168) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972865490711134344) (lf 1335380) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115557187741) (lf 1080973869248577608) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 7231790286609372577804) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 1062958371496099910) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 2214830105) (lf 83568521281560) (lf 2214830105) (lf 2214830105)) (node (lf 13490495625) (lf 1004413777510744084) (lf 13490495625) (lf 13490495625)) (node (lf 16980484325) (lf 1062968269248233492) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 9150666010240467468316) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 105015977869372) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 129755660517446) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 13087653934) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 105565330604086) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 103363220307976) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 127557845188664) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 1135026963804553306) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 14630469716) (lf 1564847) (lf 1564847)) (node (lf 129757943210180) (lf 9396191244) (lf 129757943210180) (lf 129757943210180)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 900803493995544600) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 14966734898) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 107763548586026) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 113261375242286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 118760544133190) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 14764900444) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175955) (lf 878304194132918326) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 900822185693216826) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567303803656110108) (lf 891787497708126216) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105567) (lf 990895279899902012) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 9150269686876188377104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 8560181039900245147660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522841)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 8117414155484147122316) (lf 900799095949033488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 1044909887320743944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 747678909788897300) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490135177) (lf 3490135) (lf 13490135177) (lf 13490135177)) (node (lf 3959808043) (lf 7084369465202851627036) (lf 3959808043) (lf 3959808043)) (node (lf 15906611397) (lf 14765514844) (lf 15906611397) (lf 15906611397)) (node (lf 7852679251) (lf 13153894456) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 107212048072720) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 12482723892) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 127557845188703) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 909820591002435626) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 12885450816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 117660629778496) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 891787500795248648) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 1062957271984472132) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 1319055) (lf 7084252369413516525592) (lf 1319055) (lf 1319055)) (node (lf 1477237857281687560) (lf 1062926485121916940) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15772246187) (lf 7748515297854340235284) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 164933992415244) (lf 9150485866255372320796) (lf 164933992415244) (lf 164933992415244)) (node (lf 8781650092016033906830) (lf 122610043469874) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 129754989428796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7748434236364146507923) (lf 837759151358033948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 688180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117012018962432152) (lf 8559919828922833928200) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852675792889672658288700) (lf 1062957271447273528) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 136352529055828) (lf 1946378251) (lf 1946378251)) (node (lf 105565801365660) (lf 119860189937736) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990819) (lf 93467883945996) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 1062960570519355466) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 4362346521) (lf 1134990677303001112) (lf 4362346521) (lf 4362346521)) (node (lf 15638143177) (lf 990873288258060308) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 93469628776486) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3309941) (lf 5301739535) (lf 5301739535)) (node (lf 1581231) (lf 95663149187118) (lf 1581231) (lf 1581231)) (node (lf 102158438020455122562727954) (lf 945863680263340100) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 13556940874) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 109964249595956) (lf 86321931657349) (lf 86321931657349)) (node (lf 11511308765289750364184) (lf 109963377180726) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138003407855771) (lf 115457848393736) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 7305793462074738245692) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 16643981396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 882782497342423052) (lf 7449927719) (lf 7449927719)) (lf 3440913))) (node (node (node (lf 40133315338247) (lf 3293515) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368103) (lf 10201235480) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 14966816828) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 120957688315946) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 1135002771931168814) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 1062958370959122502) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315186392) (lf 7231889380094826070054) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10268893319) (lf 107214598209590) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 981886979388637242) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1044909887320424456) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 8560181070686570725444) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 9150287701274697891856) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953868501719538221060) (lf 122609640030271) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 1062968268711362572) (lf 66527500755017) (lf 66527500755017)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 270351) (lf 113259361976336) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 9396019212) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960523) (lf 846758097833099284) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033271307) (lf 3440987) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 7379535384781250838556) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 15570108511) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1769528) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 13087408144) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 12885426228) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1044956066809110620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 945853786067976242) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311925) (lf 136352327729216) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 1044953869933412360) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 8707809067571555745862) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3326265) (lf 4630683653) (lf 4630683653)) (node (lf 1269903) (lf 9297861658262689251352) (lf 1269903) (lf 1269903)) (node (lf 110514274869385) (lf 14966489108) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 882786898610257940) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946296333) (lf 3506539) (lf 1946296333) (lf 1946296333)) (node (lf 11142328850567594852366) (lf 10469670940) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174932169) (lf 122608700391480) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187076642734132) (lf 115461874925636) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004497941) (lf 10940022812) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1080981565829988404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 7305577260705321746440) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 990900775847247928) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107389979) (lf 14362632278) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550108) (lf 9298276015816687157320) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852597349) (lf 107761535320076) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 8560280157574954451026) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 12953329821) (lf 8855256894083166552088) (lf 12953329821) (lf 12953329821)) (node (lf 8560262138234951729288) (lf 122605479559188) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194347) (lf 107763280150566) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3424633) (lf 9731956875) (lf 9731956875)) (node (lf 1974465) (lf 9150404811357684154414) (lf 1974465) (lf 1974465)) (node (lf 133605361344659) (lf 990899676537126980) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 129756465823826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83572884127876) (lf 426019) (lf 83572884127876) (lf 83572884127876)) (node (lf 33539064487979) (lf 1116992771199762486) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 129751499767816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 882808888842813500) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559293) (lf 119861129461846) (lf 17248559293) (lf 17248559293)) (node (lf 16577798375) (lf 8560136003903971360780) (lf 16577798375) (lf 16577798375)) (lf 3178773))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 131951596797976) (lf 12282355879) (lf 12282355879)) (node (lf 1941707) (lf 13289119814) (lf 1941707) (lf 1941707)) (node (lf 1657395039200706664) (lf 11945836594) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 3408255) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1089973376620322978) (lf 138550143057966) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262509879316) (lf 118760812568650) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315186392) (lf 972880884745601062) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 119859250413626) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 972880882732335112) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 972892981386952772) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 900799095143563280) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 12818907144) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757368004680) (lf 9932570644) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359007))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 286725) (lf 286725)) (node (lf 121506572181645) (lf 100065222246416) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 891817738707189768) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 14496727060) (lf 16712016103) (lf 16712016103))) (node (node (lf 110511187370119) (lf 3277139) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 7379481341585722294300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 14966931530) (lf 15906463885) (lf 15906463885)) (node (lf 16175177961) (lf 115460666966066) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 1335363) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579221) (lf 100061195714612) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 122610043732050) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 1062968270456193062) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 1080966176089964602) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 9150485886046581620800) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 972885280778911752) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1044953873959944260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3522863) (lf 1335435) (lf 1335435)) (node (lf 188431) (lf 119856431841296) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 882782499154460684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133265261412394) (lf 81371645542420) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403029131) (lf 3277149) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 105563585773596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893198023) (lf 1564788) (lf 13893198023) (lf 13893198023)) (node (lf 1126035163082014898) (lf 107764756545596) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013707411) (lf 837759151089598488) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 13422362676) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043081) (lf 76974940848136) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732019261) (lf 1062952873400696888) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7969714099905612644488) (lf 13826023502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389107765) (lf 113263120072776) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 8707908112678497615880) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 990900777458040902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 1826967) (lf 819738698689445912) (lf 1826967) (lf 1826967)) (node (lf 119310502125705) (lf 1004410478975811604) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484331) (lf 8560235087493820203028) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3441009) (lf 10537279629) (lf 10537279629)) (node (lf 11745419407) (lf 131951865233436) (lf 11745419407) (lf 11745419407)) (node (lf 16174882961) (lf 1004410481660166204) (lf 16174882961) (lf 16174882961)) (node (lf 7986798679) (lf 13154287684) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 927848737299611694) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 7379562420672666271798) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 93467615510536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 1062964968028782648) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 14631329882) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 136353267253326) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 120955675049996) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1062977069904658536) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 1335331) (lf 8855301930079440338968) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 11409285162) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 97867943788586) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 63225610018867) (lf 7896107279136445759534) (lf 63225610018867) (lf 63225610018867)) (node (lf 8929206034056095482002) (lf 1004413780866187334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 1769588) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 138549404860468) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 7379562422871689527354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 8707628889501600137224) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 1044953873423073340) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 6715299469142098378768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 972885281047347212) (lf 16577781959) (lf 16577781959)) (lf 3375385)))) (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (node (lf 8117288054694580748428) (lf 7379562399781945344016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 1004418174752014344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 9933062164) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 1908873) (lf 10469408796) (lf 1908873) (lf 1908873)) (node (lf 1941725) (lf 1769663) (lf 1941725) (lf 1941725)) (node (lf 1974505) (lf 129754318340146) (lf 1974505) (lf 1974505))) (node (node (lf 1187977) (lf 837759150552727568) (lf 1187977) (lf 1187977)) (node (lf 64324987412501) (lf 864793387331960884) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 1062972121699680338) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 7305793452179133595690) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 981890282822516800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 12885590080) (lf 33539064504349) (lf 33539064504349)) (node (lf 827427) (lf 972886380290555912) (lf 827427) (lf 827427)) (node (lf 8658034753) (lf 990899677946413124) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 9150666003643397701648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 122610043158540) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 846758101591228436) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 7315218445) (lf 900805693018800156) (lf 7315218445) (lf 7315218445)) (node (lf 13893165199) (lf 1004418176765280294) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 14497054780) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 107212853116956) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 13825065012) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221000) (lf 7231754255613330292744) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 118760409694264) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972865490711117960) (lf 688195) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139101174472891) (lf 1117002666804412488) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 7748299120674179547148) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8117513259410799607882) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 2214830097) (lf 10200973336) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906181) (lf 945837291984273428) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135039063399416036) (lf 8560280123490093989908) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 3539313) (lf 1140973579) (lf 1140973579)) (node (lf 131403384971431) (lf 9298275991627431346204) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 891820484734795844) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 13288505414) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371454885892) (lf 1135014320159031342) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 8855301946572114755638) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439131) (lf 107761266884616) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548160517701820) (lf 1044956066809086008) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698111115) (lf 16107044899) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 1117012562409111636) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7305658327697637818380) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1564728) (lf 15772278987) (lf 15772278987)) (node (lf 8855513644349823500462) (lf 108863060230186) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 981880382318870574) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 122610043633734) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199416) (lf 129757942218856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838659603) (lf 864791194952532022) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 7896107285733515526202) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492372788973043740) (lf 945830694041878536) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105535) (lf 8707908141265799938108) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 6715317483540607893520) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 122605479125012) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 972892977628856332) (lf 1908841) (lf 1908841)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615890572) (lf 7896107262643771342864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 1062924286098661384) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 7231925398996240449556) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 100066027552796) (lf 7181033515) (lf 7181033515)) (node (lf 14832672909) (lf 14764728412) (lf 14832672909) (lf 14832672909)) (node (lf 7852679219) (lf 13288128568) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 981874338628845584) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299797) (lf 1135009369000722484) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 129756868477023) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 118759201636402) (lf 16846315739) (lf 16846315739))) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 9150548936441364922432) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 972892977360420872) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 972892981521170502) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 1564833) (lf 7379400274593406222360) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 122604942688268) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 972885281584218132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 122607492825138) (lf 1695945) (lf 1695945)) (node (lf 112434676557187077582258228) (lf 12617416764) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 131948912214068) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117012018962432152) (lf 81372987424776) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852675792889672121417788) (lf 107759924707384) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 138549404860500) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550138) (lf 131954818023496) (lf 138551351550138) (lf 138551351550138)) (node (lf 8929278100447367282850) (lf 97865930522636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 990910679370924114) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 4362346513) (lf 7084369463003828371480) (lf 4362346513) (lf 4362346513)) (node (lf 14564270217) (lf 1004423673115541524) (lf 14564270217) (lf 14564270217)) (node (lf 7584210991) (lf 97867675353126) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 3252619) (lf 5301723147) (lf 5301723147)) (node (lf 1433745) (lf 11677368366) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 1004418178778546244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 14497235026) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 13086916660) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511308769138242404376) (lf 9150485880549023481910) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9224371956933029675210) (lf 14496628744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 972885284268572732) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069837) (lf 16644333688) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705601568) (lf 16912449620) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 118756651499532) (lf 7986798631) (lf 7986798631)) (lf 3457297))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 13745036271621) (lf 13745036271621)) (node (lf 10846928735012479320070) (lf 1116976278525345816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 13154902084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 127554758180906) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 117659421818926) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 122608835002438) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477928) (lf 7305676356389798494246) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12282175639) (lf 12215148598) (lf 12282175639) (lf 12282175639)) (node (lf 138001260044443) (lf 12482936890) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353181) (lf 74774575775752) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 8707755023276515573828) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 95667175669776) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940559313576148996) (lf 14967046207) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 118756651991052) (lf 66528037642313) (lf 66528037642313)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1204359) (lf 1204359)) (node (lf 778273) (lf 981863889644453904) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 14966423564) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960491) (lf 882786895388934164) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3490139) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 102265050841116) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 15571083368) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 14764703800) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 5570256915) (lf 5570256915)) (node (lf 31339772796967) (lf 1080969471201902644) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1062970465587028060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 882808885621522488) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307817394325) (lf 1080973872671359048) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575901) (lf 138551351017536) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 1062968268442927112) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 945864781184254022) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 1564827) (lf 783709901536215064) (lf 1564827) (lf 1564827)) (node (lf 14564270279) (lf 1004393986301149204) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 8117459186528457113620) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 1080949679992766492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893181585) (lf 122609103093816) (lf 13893181585) (lf 13893181585)) (node (lf 2023543) (lf 14497120324) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 14630469684) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398278171) (lf 7748299118475156291592) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067049149) (lf 1044943972181000248) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85232590957988797898440714) (lf 14362894422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 532543) (lf 13825114190) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 108861046964236) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 990907374527807570) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 10805780625) (lf 9150404799263056248856) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 12819152934) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3449251) (lf 9731956871) (lf 9731956871)) (node (lf 1974417) (lf 102266258800686) (lf 1974417) (lf 1974417)) (node (lf 1089990970954113218) (lf 1044942872669577284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 14093811794) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 1335348) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 131953610063926) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 9127755784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 972886383780216892) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 1117024659922944112) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559265) (lf 138552827412566) (lf 17248559265) (lf 17248559265)) (node (lf 15638257863) (lf 8707709956493916209164) (lf 15638257863) (lf 15638257863)) (lf 3195157))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419399) (lf 136349643374616) (lf 11745419399) (lf 11745419399)) (node (lf 1663117) (lf 13288333382) (lf 1663117) (lf 1663117)) (node (lf 132507192107241) (lf 103366038880306) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971768328) (lf 3441023) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1089971177395601554) (lf 9298239972726016966702) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544308434414017740820) (lf 122610043666506) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754200363224) (lf 7748515307749944885286) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 131953878499386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 8117414143935113560072) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8117513256112264724548) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 79170474770448) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490495621) (lf 9127583752) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044872) (lf 103364025614356) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p32131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c00085d304f10f5e43188e7117108ae115848d07ad08ae1eb8037045615262498ec4845700dc1158e5d07ae1c940ea80d300f2035407780cd00620024001847f0f561864233886f10ea1e9c3d98865102e1eec75c83ed00da17ac7f0829b902a00dc01a8e0118ee31ec018800700063a9c0658549004a029c14d815706b605e41da83db049520561568548902300940af43d7806e00cc6de83d7006600dc6de83eb0e4a01e406a80310012000c0008811080611e421b8dc11b7e186423385d10822204e360886e8bab00cc01b8dbd07d600c4004800308f2370430c846710de1e9c43287bb0baa36fa408c7250b7600cc01b8dbd006a075403c80d5006200240018dcd08f212246e08dc70c32119c395886d0f4622e445f88d10c3e190c2c985f10d6613ac7f947bf82f2092a3dec7b710791ebe3d788868f77002400085d108211ee63d388ba8e5317f42c986b28e4b08ac1aa8037091a39741458ec28e131ebc41646c18f4e2192115c1d501a601e406a80ef006e00c40048007000208ac2c585d304f2202440687a30f6622e443384110a92188e01b8033006236f46df83eb086e100c30fc5b90bfa37343728db88baf186423345d5886e100a2c5c03700620d542a4c0cb0152123473644ff90e2235c44244d787d6100a1aac037006600c41aa8dbd1b920b9e1f5844b08050ad63c4867a853323a4405422b81a601e4116822b0446087401b8033006a001c000829905ce174c13c880910161e8c3d388a31172204c44188af056a162c2ca861b0c3e188c31285fb0bfa1e3433c88c3118a1efc3dc889911f21fcc445876503c6079436186e10756135c27f85490ad50ad6069822b0446087401980350012001c001829b0726078c3f887f70f7e1ef441f881b06ca0ad438485bb0b310b9e0ea80d301aa03bc01b80310012001c001800105ce09e440587a710de175406580ab0f56189423345d5806e00cc00480031b7a151c30d847908ce3702173c1d501a603540778037006600c40048007000616441738393055a0a6c40b87b310ea175c2a3cdbd07af122c6e542e78baa16442c4829903aa034c06a80ef0456088c10e8037006600d40188009000e000c0f187f10fe61fdc3df87b90f7a20fc462881b056a0f5c06580ab05cd0f5e0198035006236dc6d5835d824e057a175c7b310e90b9e3d5846710da21d43d187b3117e205c14d83650ea61c1c33d864285330b9c069807900ee088c10e8033006a002400380010a8e09e4404880b0f461e9c41c88b9115e1c941ae829903c60f5c3f987f70f721ef442588db10360bac15a85bb0b3217ec2fe86c10d2e1e3437447259056204c003800500060bbc2ca829a87af151c004807901aa0004069800704f220343d988670822202c3d3886f03aa03bc111821d006e00cc01a80310006078c3fb87bd10360ad430d872485d708ac10e831f05d60d4c3c783d68a8f034c2ec85d303aa03540778037006600c400380010e5221bc3d3880b04ee0c7c2a3848d1d291ca62ec85d30b2200dc01980310012000c392c5470baf032c05584670f55151e1aa8dc51b7a36fc1f5843f08050d566de85c91b910bae0038001063e0d5417582768637239c40442eb9012239c41c42e781a6088c10e8033006a001c0018001074a078c3fb87bd10360ad430d82e704ee202c3d3881305360d84175831a86af174c2fe431b8002034c003827710121e8c45f880b0f4e21bc44188af101a1ecc4338547107200cc1d28035044608740f187f70f7a206c15a87f50f7620c43f987b910961fc43df8899111e075403c807701aa03bc116822b044e002400187250bae166420885c10636119c1ab84d707ae1d5428545d781de03540ea872500660e9401a8223043a078c3f887bf1132223c11682270bae17642858fef09ad1c9601b8033006a00c400480031fe6119c394454780660e9401a8223043a078c3fb87bd10360ad43f887bf11f2226444781d500f20354077822d044e00dc018800900060004392841108ce20447f984d70d86142a26bc22d0446002400284d709a615942a34811819602ac3d5c48d1d751c96116822b0b1217542eb87650f0e1e3432142e780660e9401a8223043a078c3fb87bd10360ad430d87f50f7620c43f987b9118a1fc43df88f91132223c0ea80d301de00dc018800700060004192831f05ce0b9418d829b0b8220444098815102e1e8c3d387ab0f6622fc468880b110a21d413c85d30baa17647f787250c8619ec3a9878d0d661ca41168227044600cc01a8031001200142858ff309ae13ac2a3472981960094055815f091a38ca392c22d04561ca439287649fe736ac6e18ff18252057a7f7c0d50012000c23347d791961f5a7f6c17d030200ba7f5c17f02f600ba7f4c17502e600ba7f3c713038e156a7f2c0d301f92d461df83d694bf049c17f4a5794be2d441a7834314ad2d4652f8b51068229a252fc34d067e0d2c52f4fe384de0b341504b69871a2da27f0c427096e10a27efc2330476084a7eec25902ee06b27edc235047a084a7ebc4f509d23d226c7c42d0866363a7eac26f0b4e0bd41434fd39fa63f547eb8eb69fa73f4c18983051d213f663b78767038a0df27ebc3091cfd3f567498fd39d4a0c3473e4fd180ca01a41254fcf808a057a7e6cfcd1f9e00cc6d54fcf9a6e3f3601a80391a4d) (ReplayFast.packedGroup 6 0x21d61e0887490cf0f9443340798b9201e27f3c5751fcd0b4e1e682d2896b161c25a42a184e20a82152c27105490a8e13882a28aaf160c2ab447787de11da52fc27314bd0cde1e5833686770f2c19d433d87960cf226fc3f109bd0e061e4838086f70f241bd437987920de2143c26f050d0a9e13882a69fc702b47f142fb84e60bea17fc27305fd139e1f884e689c30fc4270442787da109a292c5850a49148e2c285228a431614290433587960cd219cc3cb06710c0e139830285fb09cc17e430184e60c02154c271055110a61f68428884b0fb4212442187da1082211c3ed084513961f884e48a3b161428e451f8b0a147a1f0c3c707c1157e2c1855e8ab7160c2ad45598b0615622aec5830ab940fe1f6903ea0570fc4815501384e2404a2ebc5850bad085e13982168f4f0f2c3d350598412056a3f4c8df0fd1415e11181e28fff1ffc117505583e2092a829c03d07f1400680083f8912b22ac44a483591be20d2828c0650495413e0e2820ca09b1ae4825c3f92093217c46a4e1582323c0a708ce111c29411e16180ad054941163f188d4a08717a42f086f6a0830184036845ca07f01b42f5842881c7039c071802e87f30f8c1fc4eff87961b440bb83389c271c4c2ba874a89c70fc42714e119c22384c27d8efe9c2313cc2778e109aff06dc0f34d4189f613cc7c047fb90aa1fea699c1bd0e1a13342a24d2d84be0692692c71506f5079605e88af03c9100e02184028cbf1614297465d8cbe19742db48dd879605dc19a41e191be23720edcd2d03b6077c0f08d2483b735040ed8d329a5b34e469681dd1afd40f616082a29ebb39447c784f11f7d3c163b487710e8d3c0e1f1803d029a40041fc44e38d4a138a70ace151e0a13c47814e2f9c5e3d942788f5c89c704cc271503b88ba129c214503987de18d42db5037808a15221bec3c906f940d6118823b034940ce11c8247034940c6813825904760842817c12909c940b676b84e91d7d40ae2c1858509bd40a62f485e50f090bb613682eca04f09640d2502587e204a427150238e2a0df2810c79707c1407e1f884e28f8f22a43e3501d84be06b2416c3ed088a177c212481d905a207280dc0d3057d406612d83b10aee40521bfc3c906fd405e1e4871506fd40560e28212a02718d405982a6a0231e1c3568734a01f16fc2fe43f587c60fd27d0c45d095a10a2586cb0d1f0e10c47b84b219fc21172586c433085e3e82529ca2b017a2b22524c4330b7e0fe2523ca57148e29245818351161929261a283491641291e52b8a53148e0d1c524500d8ee21d9c37e500b82f21482804c2310476069a803c5c307f5217e454885ea00b08c411d81ac8fc722a43f1500387c60774394886d200321843f2c8470fc936966cc8da509de36227ffc5a50b4e1c827fec14503cd3fee3cb874c9ff3195c1e280d305793fde47688ef11893fd632b863f0cf13fce3c583d49fdf22ec3c987849053239c41441af9d8a170476341ab835608cc0d74ebb8266139a194c3c3065139763e088589c6700dc1fb4aad805e3fac17b8338950f2124474c8fb10391fce47787f291b70984468c179035922ee388870f0b6d22be11180fa91171c4c2ba874c910f0114004802e910705dc13081ac90eb1c340de8364842f1a9409982fe842b0854118821690db0c3c27d8119029d219e2ec805b08251f0647487c090cb0114102815e8dff1c543c246fb8dfe1da437d4863911e23ec3f3483d902a215a40bc5a10b36110c212480f84b206a2405c0cb03de07ec125480980be017400987bb0fc30dbc12547bb8402041406547b38e5a1aea3d5c25904c20ed23d3c6db03060ce23d1c86d11ce215a3a8c029002a100a3a7c19d032e092a394c5c5007a13ec1fd47258d461c7c18046b589e6046c0a745d78db6060c29045d591821f820b0c7eb1156238a0adc161002e056a2a4c0a90195151e22a861504571bc4379878480f30fac227840280130494091824a800f001c004848d001200dc2a44009806e00cc2a340078456034c03c80d501de03342ea8007091a00222c9c5870cda12d214dc2ad1ce9002601b8035006200240018c7b18ee380423f87ab0c32119c43788750f4e1ecc4058865102e1c943dd8e5d1d7209bc1f6806d0bd63f8414d81ef03f6030c4044007891a001a2c5c74f0ece1d42003c0371d86218c41e803708fe1eac2eb886f0f4e202c43687a311a212447608ec30d1e00d47008007000209d439482791d7216242c985cf0882185436f8e951d8e203c39586b505260c4c2c582051d4d20f601b8ec3107a218e1458e5c907b00dc76185a30b42167423f87ab0bae21bc3d3880b006a380463b8c7b0062001c00082750e5209dc75c831d0882203c14980a9054e162c0e281fb04963fa4091806b1fda0612407c037006a380463b8e6d055a3a9c1028a87155a19b416945d78012000c2eb48099fda092a3dbc7b7101d1ca600480070002176413c84110c47203430fc8a910cd1756069807901aa00cc3118db31b9a00cc01b8dbd07d60d542dd8009000617542cd847909120ff46e08dc70c32119c395886d10de1e8c3d388b9117e2344432861f0c861eec2f88dbf0e5201b427584271b8614346e2462386aa174c3928809101a1e8c3d988b910ce1eec31148398eca19ec47c882d91f6230a40dc8e710d920563d188628e4b)) (q (ReplayFast.packedGroup 6 0x22de42088b691ef0e5c47b4887815209c444351618ace15945eb515f869205a4362832aa2bb18fc39d515b830614928acc6c30dd1455e0e0820ca2ab04c4096824aa2a701040ac515187920714125514f838a0dfa8a6c07b21c143767ea90dca29709f41695049a0921aca839c1c301ca41ca885c171221545261c39087852a421a8a3c615052145160fe8008a28744547e951418092057289fc36716a22104425513d815244ea87ad0f507ed44ee31782a4a1b70ec486d5139838a408a89bc33f141144d60d08290a267095c7fc879111d221241ec4ffd837215947fe51318e1a43fa457c24f0fb21fe44574801900203ea897c03f019544b6029827aa25701ec0c951298c660a9a893c13d049a079a892c7050e6d448e3b886d50db640942ad51218ee21c9419c511f8082025a88ec17b0669446e069905d11f1446619a86d50601445e1728874a22b049c17d51138306148a888c1790a45443e1f883ef0ab143fe14a8ff921fe0d9a886c2951ff1442e364832888eb11d4884c1cf0ab9441e00f8156a20b1e24127863f216702f4556487ba16621ea881c7fd10fd44063fd81e8a1ff210440f48f7836e1c1c47b81e8a1fb011406550fb8372151287cc23d0ab9432e25284a30ba2432c23450f790e21ea287ac5fd21e71ee442c50d38792434a878c0411fc200ba877c7e9109a0f62876c5e7084d41d63899074a1d705dc0d45089854a0a8431a9088a1d3406c47c50e785260dfa872cb5103d21fe442847ad8d3e1b72384c7090f59438e0e081c3005d43860b48192a1bf071c10950dd865a0bfa400c7d71001436e0e29016a1b31da43b8874ca1af1b4c3c250d58cb6128a869c71906fa434634f8784a19f196c15e50cd84ba4052865c2eb1005432606986571559431e0db838903d141ee1d1907aa18b034c07d50c385263fe2860c1b70e0e0d9a85fc21706f942f631782a28f7f16143df50bb8f162d4439b90b991a6212a85bc15502a600ba85ac29506cd42ce449850aa16301ec07e50af838e41d2856c0bd215142363c8908ca1571fa43ea50a981a60a5407d8ff9214f23a43e850a584860692851cfeb0675428606d84a4a13f093c05e80d30cae1e2484ec63f1559426e38f855ea1331b240b8850aa12f05dc19c509581aa1294218867aa127034c848cb5120d603ea847c71903920be41c0508da0de422e8318678a11307442ae47ff8fe61ffa47bc7370ff71fec47b5087837a1c341b3508583d2420e82680faa1030bcc19a507f82ee0cea457c8af03d141f68358b50a0f71e2c5a85079838e157283bc5eb084d41d6236855ca0e711c405a505f8e0e23e432b8295118623a441f905f057941c6236867d83a21c7c2ae46778cfa1d5c33b506f84a241b63c88b50a0d71f644285069919219ea833c7130ab9419632a84070949418e42988cea0c31fac428505f84460d9a82ec7db01f9416e32d82bea09b1f5c3fb503d8f5e217281dc7050a89406e7fb8736a00f090c0d65003818e083a7fac85f10053fce0b5818e9fc3017402f824a9c671ec44014d33845e22d2556c0fb0cf21f6e3ed88ce94931714826490581aa03f2481c1330d4a0c02480c819056523fe009801f02bd079612781e49017011440548fd87de40ea47dc3cb1559202600e880891f31e247fa48ef8afa34ca476c0371491239e137903c91bf0f1480d48d7877e3fca465c3e3200d22ae1f18e32915300f480147bb807e1eea436c03d10d90f661df83d8857b0f1415e446b87ce11aa44fc2571fc910361f2840c88270f94209432b87860caa13dc26904f509e6134827884ef09a413b42bf878a0afa15cc3c50571119e1f3846685770f1415d42f184da0bc2177c26d05dd0f561df83d487a70efc1e943d1877e0f4242ac3ed1fc10fde1f183f687f70f8c1fd44d387d2134a207c3e5081d10461f28410882b0f9420a44d187d21342251c58109451ff642a87fc90a72154429484590aa2112413c855104d1fb642a87ec8fb721543ed422f915608ba3fcc8ab0ff121f6455887c90d722ac44f47d991561f62423c8ab10d51fae45587ea8023211c00847cf908e1f3a3e4c8470f9120be423882e8f6322a43d848c991962322411c8cb1045223646f888c9063237c418489391be224a469c8ef11d9226e477889a908323bc420481991de2062458c8fb11611ed647d87b4913323ec44c488f91f6223a43cc8fb10f120fe47d883e906723ec41948c19182234a453c8c1114d06fe46b81be914b235c452487191ae21c23e6c8d70f99201e47388068f43239c3d0488191ce22023b2c9010ec922f64828764916f23f43b248b592061d92459c8ff0ec922c647c87648c4f22f4313459991661662456c8b10b31201e4568598900b22dc2cc4803916a1662117c805045d2006401822e8ffb201c11747ef900208ba3dac7fd045d06fe3f781be80231ed400847b18f6200423d6c7ad00211ea63d480108f4b1e9400847a18f4200421b1c3c106c50d961e0836486cf0f041b345458afa1512283c57f0a0d14262bf85088a1715fc28544a58b021292232c3e708c911a61f3846888c70f9c23144d587d21352823c271208d34961e48d2488070fac2015021878e4082805c585201540e61389038a0470f248115019818e4062817c3f1205d3aee3528eba8e530f8c394481780c6205a392c2730e49) (ReplayFast.packedGroup 6 0x134a65ec4cf08161e825e7c45703421db42c2877b179d2fc62c285871c6512862508caa979f1bdc29b44a18b2a326466187c309d200ec64f85bf07f6215c440853d09aa044c42e88a7094201040d0815703aa15b2250cc990f8613a464f853d0b06128460084331751128664c87c309d200ec64f85bf07f6215c44088590f72164421585fd193e1b8c370859517e2128460047c3993e334c6718bcf0dca32f2007c53d07ce317c43982eb0f5e200c00784d4894318742bd8621116a2254215853d013a160c2c384d109aa002c0b7811f0a161f0c2508bc28f87076407987c3017d2f3e671920919ae13ac29e876d0ef61bdc5e74cc39986336a5e7c583179d48ae2a185411a65330e3bd876d0dea326464f8d1b24561b94661522b9a3613d45ea5229821e1322913c76d0ef61124912c6f70cbd488e317864e8c4f128c43e86268fc714f43f15221824e0c02860c6e703c222ca3e1c7c300fd227602d85d908211a662c284490a61015e34b87e50b8a0f8c187886d02321aec35c824d03721a6417782ed0ace15141cb8169113a228441a88450ffa457c02b90c0a43f1e8c465521d8c3222143d7887110ba11a400188ca97a31cac5e8521b809247ba90cc5a705fd05360a688608a0b160c2c380b30c6a11da281c7230af1128628285030942127c69940d9803a032a06bc0d701b21e8290bc369076d48562c285832409484e1b483b4a423049c0ae50cf81b6433a512cac3017a2892907c64b099138ce22392008f9b046c34a8e328f871f343e1520d8f22195412b920ba0d20f6245bc70d116e445a834d069109d42e685c8734a41316142c1920782521382902c3f11d75480e3a282090af148060318422a3ff1c7c0e8837e8d331a6438382eea0ef01b483b51fd8f321bf237fc7950dfd47ee87985faa3f3016c13c4c5f813a317a8d9cd49061e34da8d1c59509a9456e2ef8424a1cb0c047f8c5ad054d134e269800b082532863898556992b0b0489d4c898892355a641c1c70abd31ae29c86cf0a6131962e9805304f12dd604e8b7498371744218805508212dd630c8466964710c47d14b178e2a1d22581c5d322592c062e884310bf92bbe14c87a4829b1f940a64a938db6456a472c4b905c1235612890e48fc7048434d84d48f6f10cc04047b390a62392243c48718ee1ecc637409f829e175442e83fa80af09a404f805700211ece60d87b318d61edc639830517fa0c7c1e483cb078e2c041c38b028f6f1f8c64483c9078e1edc64a820b07691ede27b8c39008a1eda3f1c4ef194d1ede1028ff08f6731ac60d87b318721edc1e483c7060a468c63947b797fa0c7c1e58b068f6731ac5fe831f07960c1c58347838f6e2182243d1f9183646cc1e483cb079a0f1c17d911505fa044c01285ad055231943d983b7191231dc61c84f10eee0f243c1876f079a0f1c1da820b1fce32543a38487190614f45ba829515dd1ece6538c8918ee30e411b823f18e60c5c3f187b31942126464a82110e5e077c54947e38eee1dbc3a484990e951ece27d803d07920f1c18b872d0f662c5c59188d507121f8a8fccca70b8a31da8fbc34906a22d2a8fac5df23d9479e2e391e68f6713cc34a87b2a3e72ff48f8c275052147b63478614a3bf005c00f9184a38f04348cb4c5f8a7a11a2603c43123a92ff662f8289238e301c5fe80331835471e8ef8c0723da47c2603d1c7180e47c62468c76a3df112426b51c7a38e306c65091ef055e31928f7d1e318bd018603091d8a38f301c2458c769027204c23351c38026135a603d1c7193616fc62f91c30512301c1fb88590f7221843e48857102a31f45fe80550ba246648ea84130dbe061c2808533191d47b601b8bfca3d7046408d8c6b236632228f4c03707f2397403f51e78d0e18528f2c03710c221643e487b901020d248074c07885a10cc60351e387920f2c1e691bf854646fc15051e18866403a8efc28918bd477609087a0a3b70f241e581270605042608491d98082068422b8096a3af05840c75183a306207446f4e1589f638528eac0550101474e3728b42a3a3004c00f815ca39f0bf417d85a7239b007c14351cb8b4a0a1a8e4c8951169471e1458c5e8fc71f8c0a751c58d821e924f3c9e7068e27a28e1c3cb079a47062f5806d050d46fe2d2801d050d46f636f8538881b174420651bb8a1a46e60318426a36f028c3128468a36b20943ec80fca3670f241e591b182661a941814079809201e28d7cba106922d3a8d6c3cd078e46ae34782e0a353209c45e51a787920f348cf51a587920f3485e5045829a411435c51a3840a0ed28d0c2071f9d467e05482a0a33b10c42e880550825461e2e48245046e461a8cdc76f0efa1bda8ccc42d0ba2403a8cbc3cd078e0b828cac50d2049464e28684452323177c213518f8d360484269518d851e1bf28c5c12902b946262288402a30b043c04b445388a646128c3c4d7230a01240d251858b92100a8c1c6570cf146061ce88d6a2ff0f0438388b0a2fb0e2c0b886c905ca0cfc19488d7106621228bdc7912123095c8485179951a2cac1cb8b1089b7169c21284db0a49434635190d0a1ab036c86a5177844603f28bac053006e02048b9ce5d07e945c60e8871f0ab545be06e80df005d45b683583d8a2d706dc8b4c70706c9459e3648171065545961d582952181458e0b586c30a11))) (q (q (ReplayFast.packedGroup 6 0x46ce0218096a1e7017c2924e5d8ae21d1a6cec1d10701020e72e80829b1f43cc1434d87a366357a3f5c3d50f661bb20dfcd9d1b1e361a0a0cd951b5210b46c640a18d5a1e1c06a858104a61ba447188d90fd621f4117917f1162063c0c984a3022e0284382813d028201cc0df87a8a46f07440e383baa46b01ac28a8426a4670dac180483190621fd2918ce3b1882394a917c7870d5a1ba206cc01301b1489e74a92271a95219e0fa80ca8c3f203430f8866a2eb00548ba522d9abe10bc767522b9aae3afc2178ec8a44f10bc74b522586de0a9a901c4070a1547ee00481569eef10c42198f76a3df1b947e451e9804a032a8f2c27d0675478613e907ea393397445551a3838a0df28c1c1e1118d0b3e167866ea2eb007404b516b82560bfa8aec06308490bbe34b811905dd45368fd83f6a2271e0c1fb51038232287a879c01d0549437605882a491f716cc47d50c78cae460a857c06921b942563c4915ca0bf094c8a64395872a417a849c257212531a62ed8c68a107041c89748698b7e21a237fc3c90dfd41ee01d83faa0eb095c8624c5782fe315a829c39f20dd40ce1cb916aa057094483d500f8ae241d27f3c573215d3aee2c18fe69c670edc68cc3bd1a1f07141c044118b7e104267fc20902bd33ee004815e99d701040d0815c99cf1b6c8894cdb8bb617743c243298d8a0ca2669c1c70ab5330e18a8d5e997b16a42d08614995f01ac2114cad847608cc10744db803e05f426d4c698c52171c2db4c638bc6109262dc0670495315e141833a988f05741074c4189ea13ec7274c0fa1a20c02605c255031d278e128825704aa278a5fdcafb01a628aa18cc2e506312fd632a80d510a2213c3ec887d1192425407e4bf38cca16da5f8c63f0f1219e25f7c0d50caa12925e8c0a9054d2f3e3b587730e8d2ece12e83e0974b3fa40d24abb84a202f406a9083218d287e34b82ec91db0c3c6364869885a414a3f6c36905411f7e1b483ba8f9f14f48d18c5e8f87005c26b40d78b0a161c06b470b87621d2a371c10d206d1b8610290fc8d7308140ad465f8f821f7a32cc585026e40cc29946278b0a14c2310c1270c3b01140ae411d8b0a161c08e45fb81520a922cbc7c910d1165662892051881164610283bc8af70bfc1c0453f8696063c83083d4809f013c23e8ca5009e141426945038ace2f32269c2af18d1133e879900e894300940ab4461824e055a208c4331155075e0ea850282db07542bc404f82da013c652405988664792027c04f09120ac464f85bb009e30f40eb9209193e160c63d8c8d18ea08242bc87231956016420884ef0d2a41220ebc48903ad10463728c7083b3160c90141d7807631ea0b6c48f009d047e31782a680b31db43bd86f700b104762e985d101af318c81f8c8080b30fdc02c842b0cbd016666d8d1b1a0e13bc1fd404f993e16142bd8587009e315c6268bef18ba0f9c04e85bd01ae311c01d84f507f6215c43088590636206c3e487cf0f72314c08f805908d2165c30e8621023a312481f8bf1187e2fec029843303b21e84807808104f605b437086e50dc61fb40c7411d98ba315c623805918ba315c62384f5085a02dc11c8241041e160c55d8ba9098602f450f4059823e13d42de803b07f621744608857102a0f9c5f785850af6160c29e854118a20fc475d8c4104da1a5c08e86e10dc6201c30e8461116a22540eb85070a1210b402c841083af16142c38bc0823f16142c385d30ba230fc81f8c48823b1a5c35c83091885035e62e8c9f18a616f406b8c510d2a13ac224811f1892174408e411f8b0a161c21085cf023b003c245861918b5035e2c28583205613842cf801723dd01463b6877b2449013e64c804f00a248249138d1b0eea1db42c18d0709d614f4245874717a23462028d22719fd013e64c8cc30f860144643803b193e16fc1f192090b0a15ec2c3809d023e2fd468880d709ea10cc476804f10ae218442c88150636206c3e487cf0f7211a423381d90a820474675903f195e174c0298b0304f245d42fe85fb0d8a195c0b486e3245504762e88055093e047208fc03b09d2317c3d183fa81af327c2df92090b0a344460784f503422fc41fd8ceb10b21ee422b85370dbe4662028cc9919861f0c64f92090b22035c67d8d11013a186430e86211a1e01445e78c0e80a300ec2df84f507f621643dc88610f92215c40a920917ea15ec2c3843300a203bc34684c9087e33ac02a811d882617f404086e10dc647248b1405189ea013c01d85bf07f621843e781d9086621643dc8bf50af602fc0eb91e123d21b8437180511a65013e21985bf009e14fa06bc5951932330c3e1803b193e16fc2bd84e907f6215c430881511021f3c2508bf31a0a334c605843301ae1354006800b023a047c267865903b2134c29fc0f123d1134e88184a283b300ec0ec80f3017d133e2c18587183638cc5d240d788662fcc01d85bf09d20fec42c87b910ae0c6c40a85910b0a15ec2c3870b0a7e035c60d8ce7207e32b40298b0304f245d42fe91e90bf61b1432b81690dc603c40798d3281af1c2c219803b0b7e13a41fd885711022054430859707c6134c2678cbd01ae026c31344d38b0a134c5d98e33887e339a65ec5850b0e133c65e801119ce014c81f8cac8c4f02dc3134cd3979e330a313c659093618e431347ed8fda22f2269c5950b22) (ReplayFast.packedGroup 6 0x36ea98cc0b106e604bc0e9531780c6318a98ac5db0cdd4c4e20b8ce6a623172c201530fa0c20f42452c56b10b7229442d4de589e63792729cfc109e2394a981d30f2606383a987c4ef09f63812825c5c5007a13ec82586bca6174c2c772530da61a3a8a831d06325c10b3e2f282cea61b39a41578db89cd70abc1588e6a9a8f351c693530b9ce60abc6e24d47855e351a978d2db25e13756831906c9a5734ac2198dd49a6b13d41fd4d319a6210b469a4fab886610bc7d55063a0c64b62984c1830a654c1e76c8e0909e63bb2982c5c51de1397e02980551cbd388670f8e2709de3882781c11b09e23c0a6c6c5c30b7e3bba6c2c037149135166a284fb09e23d226a2cf3709e63cb269fcd851a7634fc2778d449b0b361427d84f11b3536166c684f31b094c0e2788edea603215c40d8468a5ff1a5435d52fd9d7a38042798ec6a5f714e429781790a4929661a38a58a5f3381c0c48e9c9f733fa40d64083915600dc0414f899f123f242778fb89b9f01540298dcea5ef00f427d8a4893db1a944f652f58b8606ba978d2f1154d2d9e1c48984953b2a74551839316cd4b3e318866ea57f4b3c95f50698f2241a483752f388aa0a42978c39316d54bbe29488d0953b0e7c1c38a9c8fd709443f552ed834a4bae0d581790a5d2d261a48b48a5d3455427052e7852a433a972c5f70cf54b8e12a892a9c8b39142778e38a5c31e441ec52df96be0d1453e42bb852a0aea6f6c42f1bd94b76137829086c70c7c1b152db873e0e1c54f40c5a0c641b2060c0c1018a3faa922cd25248a408a96cc7910cf14b5e1f683eb08b94b3e12a825114714a96952838b07462a7a952cb8307122b2a924c23b048602d47f45241865208841b240a1869e1b0c0b580a0a303240c549515980b609ea89bc4170a49106e20d8524a0a31e3c9674d7781aa034c57649f18d5a1e1c12b834d23021ece3d991588f03095412689f08eff1e043bf92a520a20a1a4fdd04d01ed27b609984e493d335dc2178f3693cb27944f68a13069e27a24f6c34b069a27b24f2cb4313f60d444f249f993f2490450949f9a26e0d341a389f8a26f44dc5a147eb8d8a0d1c3f54a0980b64922502c03f012d279e50489e706a20d245024a09942627b41a28a08a5ab1ab43578a22a5a70e4454e52d1885a380a967c787173d3d3679d8f4d085a3cba925c7810efe04ac9255255954e2dac1cb8b9e94cf04a40ac47eb8f1e1faa06fc0df00dd297652e834714cd46be92a91aea54b01a495252cd82321e82965ca471d394b261d48ba2a58f3d9c7ab84331af948ee91d8b1ea58b178c21052bb8b364aea010c021003a004c1418feb00dd49b6357926d14f14b0e7648d5708623b8a960ca6f06a22ee247dcc5711f51bbe94186eea57f29941268aa696af0d345ab4fa19f42178c22e52bd8b8e4a3295dc59d0cdd4ae61cd839d159d4a963c087730efe1dac95252b79f1e3f2c2168fa6a56b3e942178f8ca567029c052824a808f011c06547e18f021dfc95092730fc14ac6009801501d94abe097836b05f54ab60338424a55718c415252a985ca442a953c0b104954a968148286a54728e40a28a4ea5331b947e251d786a2475a3f3d2990fcd2df63828b7c95a30d2456852a18c620a8a8ebc39f027e15941ea48318d8605ac8eb86ec863306dc3578145063220c40f1529f877a0df294ec39b1ff94a6e0108424a03b02440bb901ca53306e43da52478b4e16b433743d5849a0f5442688510fd21fe4923516386962d0a431c86322c543761bd90dd06f949160e682a48fdf49143f752978c961d1a94ac43f0a494a4e11d8380a52318a4327528f84de09cc19b5247a48e063a946c5db0c294a2e06d906497e719a45f946e98f0e1aac37448b78f2222da931c1430d5e498a944c27f00dd48fe91f88d8a50f01140ac528582f20244295901ca5070fc41f6851ca50309cc1f886a50b6d49fe1878e888a8b1c340de85448eab3b2c2178ec28ddf3fb429146eb8dde1d54375527d838e139293dc1c7041d49e63558734a4ef03b412544fd8d62051427e527587621d22939c0ad054949c680f855ea4df2ef45d886af165521ee06d817110f549b635586ad149949ae3588b42a4d30784469925d8d5a497243dc4070d9221ea933c13f032949962ba9078a4c7475c374526186d20a8a92fc025003e03b219ec1830679496e0b88508957f496c55f8a90a4b704f409f8b36957f050c55f48b7878622da2cbce0b24b63bc203fc055233a165c03f525d8e661d6c374525b861e3a3292cc76b0ef21bda92bc3af0601187e30f91f890f721ec252525586a20d145b24c47804a070c623525382d20ca23e0c7c10f4949462ae85570396407a586c6c30a150cae41a832a837f2c340df4eb9886610c475c524f86e6092a926c48d0b99492e097824a974b168c2d08ba4a493176420a523383a207242724161832605843744fa983060cea7c8c01f012d3c4e2178f129b4f369c7c8842f1f5147e62ec91f8a20304bc9194fa38372440489241ed9b3e3e242178fa283d748dc2ae419583d608640f64191832a086c0c852478442079a922c8350651490e2af8578a48328141a189faa47f20cc8b3523da47a2d0c585834914a148f691e834f0686297291ecb6506822a0a91dca67069e2e8291cc29d076d380e7678e03061e3a0a433c0a710cd)) (q (ReplayFast.packedGroup 6 0x49da927c32d249d3b1675f8ed709e2381a6c6cd8d1d8a16ec76153f79dc61b9477351efa3de3f1a79ac79b1e692b761a08adca7eb09649a081a8a7e705f42904b178f2e2c5a6f7cdef09de37da9f8c2a5054218cc1be53ef8b4a11da9f6c03d07ed4fae2df85d322994fa648187a6a7cf05e4367852b0a414f967fb86748bfb1a5c18485fca00340040a5433d8db60cf2267c433099e10429f1c261265d4f862f587a7050d4f7e00e801523094f76059863505494f6e9b884e4a7b316748f653d78b4e167c30a53d58a5a4ee283ec257073e02f483e506ba0d603e2994c6c3265141be1c4906ea7a70d148314fa38ace3e8a9cfc79b273d46068c087a6a7a313d483d53cf851e06b286bc58521ad4d3e8688302a0ab3f4c5a150458d2a046c8224fd1801205740af819920a908768d78a8281ff01047e840f981f2087407f46ed8f1a213442781e111924d3c37647fd878605a43fe53cd89261d329e5c63f26393fee38a8ffa91db30f44768caa90670e4441953c98f362eca953c25d076640828dac2a1015a4a9a856c0d30cae46d446f4f358da21bf2712c24f2159388671284f11e6935166a28e20a78f27b454950ef84aa43ba789c1211e254f16303860d0b6d4f0e2d585a30c294f061588db8a60b16fc98253bf8b4a167430a533f84e24cfa9dec6d120fd4eee871820ca77302540d553b793923b12577caef04f14ed6830818ea767041c50253b18012010467d815d03e61d3a9d7c25504ae27aa43dc65b10f517f62e9831f0bfa22e418d882904f6002c176535b8d1e1322934c0a924830814917c10d21f93c762e386890c9d386e3c5863f26b6054246bc78b069a235c42692691095386634a84d491b3236470d84ef1c31236627d84f11e3920ce1a182e50d8a1c1c41988d9245d20ce419883f24814eb62b188eea75701ec0c650fb8aca43ea9d4c3af2045226e44d88908fcf1f9c0c753a7879a19ac3c2539d8bbe10820e7c1cf27394dee01f937aa74b05e40d3c259034d4e8e09e8b34a743074438f837ca73f09841f052dfa5be2e6a9cec1cb005d430e47490c2a137074484d539b8afa2f32341c68325191c6e38b871b0b6d4a5e3ca9296a733012426b503d8b8a40f2250c01509414e5e2ee86d30b6d4e562c08bbea72713d4689539183ba21cc9c7c8a70ad94e3601d93730f460fda9c5c6810f0946ee22391ba88d716042be80a30c4a11aa9c4d375225a4de29c3d1951a194e1622393838082068404b538183fa299a9b9c5810afa4dca9bfc20721f94df627a93798afa4de281ec4ef07f240f4268c57d0afe1a54268537b815600ba082c0a725661d3c0828a04a6ef007c80f48cb8afa15fc277869526ee232a9bcc72b0ad54dde81e84d0a6eb16042be861908c510362c0857f08194dce04e8464a69707742b6526f88ca44b640d88a29fa304a40174f138d360bb2234c61908d101662e9805310ae016418d912c8fdf14ac9a54115822e045408c87ee9e230f2c36887848c1701b493746038c16180c2db4f0f8d9e1bda75ccfd1050d35962198f129aa33c3c78884311ac903de11380f68eab354475c8754a4df17ac2124d519ab6353c2168d50a2531b5c2914baf86e244a24f0ce01061e3a024dcd0d105f926d6937926b164a1ab45d7495792ae26e44f086af12d1255e93589b50d5a255a935c6ab24d54dc6350869d0f093af62758ebca6df13bc76c536d89ea13ec70447b384ae1e3c3d983d8a6d7093c1d580bd03d14da638a83808e631c142b18730a6cf095c9b2c3a116a142ce12790b2a0b7036c82d53638b8e18529b0c7f310960f429afc6cd0d9616da9aec3d9044e21343f4912aa0bf095c1a290ef20bd4d6e3ae8732a6b343bc0c7516d84ae45b28c1d18325c945b68b680fca6af1b448f04b0d82d62c32895c25322554d5683092e0a6a70a3c37d53518f261d1a9a7c7610cf54d3628c806b084d4d2e367852289bb13742af53498b92135a9a3c421258a4d162f38784a687336c30a5009a012083a7a0c5cb09ad27a64f48f409f8313a427a8fc0a68305540a983cd01c6092c0e190b6a67f09bc169533da0260b4a99dc2571ba94a260429288a6730fbc1f5849a80cf019c21153378cae4b9299accad03512fd612b8b50903b095c3c88bf516a119e632b8679103a0afa972c78d25c94cce14a92a49f7f158c2668fbea35316041e2865b23520afa998d16d01f54bd62fb92f4a65f05dc0d2532d851e06928a3c26f0b56168c8a3532b8f1e42425b4cb6907320e1c5894b6996d22c6a994c5f70dd94c9e7298f92a53716ac94d5325a64a2c641d08b2aa64b0e641d38b88a64719546ea507da0fa03fa8bdc0d522f54c863838218a63f166c2d2864ea5eb4bd433d531d849e0eac05e8fa2a27f18ac32743678512069210cc387052a1e4432b8219057a0874111913e8433207c474884110920d9c10c906ca54b433c86a908b90fa20920a8c79121160f4a0a5c151000a052a92ad2a524a94c6e5f08be90ace2b1a97ad1830dcd42be09590ae859f18c416752bd8c724bd23c0c2530f01499633f92bca4a70d2492950a18cb6428226dc6d309b544e638992649f531b6c7d450f3876244e2590d2d716413e8696b8fa09cdb018c8794c63895a318a735cdb51d6927266de82af1cd927064e089c9099a26ca6dace6b05620ab46da4e6b9cd6) (q (ReplayFast.packedGroup 6 0x4a9c34d81d30a5e14e413087be91ab131448e84b9134e192c0de835b07d60fbc46a849b0ac22aec67f48d5898a0f3c260899d1362276405b849111aa4d641c1932a91ab02dc4ec878f136224fc5b3856511a9368e4ea89c728260f044ec83ed07e215f438681bd1f3626c478988b1116a2124461889510d636946d18979152626fc26690fb0a1224fc10d92a7132e4b847bac34d12c5368e2be94131e2627647cd88b5112a22c446188bd1362393c4df8f131eea130c6d14f75923a13247688f7f125a094c3fe4e4f899a496a6d2cf13096e368e972899c87af0f5c5804d91805a006c0af4957805a0fac00d83ed07e24adc727895702b206846d29407086610bc7ba4d899b1236442168da292e725cc03d890ca6572474768932b132d50ee1d79020a873025c051543787de0fc4458917f0e0a3df2a1ad14f0ece2ecaa19c779096950c6941891d279624fa696c0911a5950be0dc882aa1833e6c8cc8f130bee43020b0c9d91f3624b47d283ed07e21314260891d133a14dc129807b152605841a489789f370fb41f886c30d8a3e6a4ddc57f0afa26ea768c0d501a63b426bfc3971afd270e1f683f102d605a44e1469b814600a434d5427a4ae4082a12c78b13b92d9e5b3893ea847096410692d7847606a2070c0e1096948763c5916ca3330efc1e294111299268e06689a2a107130c25d899d1f2f269c20390a09efb271c84d89849ee31e4433d4f138caa195c768c9a7100225326f7c3af273d379e04a92d699ff15dc49f48898da21be2442c0d3220920be1df83c52822250a415c0bd11a91f8e6e282ab1ce51a6e841930a860b09043c242f19bde379a090ce9d005216bc1f583ef07e220ac18283071d5e381c75f8ed11dae509c090869b19fe3b84a1187e31112221490e882f10e23b948db8e7322760a9ca08835b067e0bc2415c0a31ee23df441580a307da0a3c78988b91d9246647714f1387da0fc418d882922b23c4c7cb4f7d81460c7c7b8c2891cc120ae05183eb10560c7ca12482b87d60fc47be83ed1ee2028c789882b05324564a12542d8da20cda4a4d411129150ae7af842d1ecd27ee0ca824f13f550a614493bca84f00b41f5801b07e240b4762815f04123b828c7c12107ea215c40d88810f42119c205918ea84b0a24780542387de0fc4768853d1dad028e1f583ed2456028a77ec2b11df9016602c841099ff00b400d8cfea393081406540a381462672455d1c901011e0e3b887670df1028e45583ed07d6117421580290b5e0a2c3c182a50145508629e91b6a2b317648ac40a387d60fbc1f88ed71d7e3b447708d57205a39cc29e803707ea028c31293008f0710ac1f583ed07e20adc7708ec91d7e39846ab902d23f200dc3c183f4915700a42d78491091e4c2c15282c1056e3b9421583eb07da3b2475f8e611aae170c455878323f1507e1f583f11d89507637b8d998ee21d224a3c257128e03f40668d98928f227c4a349c392fe2a4c4e14947920a251aa0dc2dd132d506616d8996a82f0a9486d54098ae25022a0ac6110ded1cde2b08736a5074a0c4ee49418a6231ac292492392464a9c4a049238b6600b4a0a892312664e7c92b8efea82b0ecc9e452d78c264b5a7d1c96912b61e2431f83ab1f454f2e4ea89dd138e1e249e54fa587da0fc40b4816b1f3725e454989be9eeb0fac1f683f11f4a3dd42748f9aa82727643c689d4a8230b544cb540f9dda3a2c1848e9ea8130fbc1f88ca0a50724fc2b389c69f3324fc2b489b09f1f149c36792829eff0fb41f881790a52147a71fc7d901f1200633683ed07de03ac25a4757847608cc1084109936224fc3ab842b0212200471f852f1c9d38fe1f583ed07e238fc6d28f7f0c22501c277842f1f313dfe1f583ed1f1d38fe3088e3e9c9f0fac1f8940c9c7f0fac1f692b712ae068437d495787d60fc44ab8e399efe13cc71c495787da0fc44ab842d1f3213c471f49579f7a13c4727480188560fac1f8853128190426400875707da0fc44ab86cf2506149411d82331fbe04241084d9987da0fbc33084b482130fac1f68d990212184495b4d99a8121a3ca03410980460fb41f884ef1f3210bc0848d9892af1d5c21583eb07e2255c29c940d9f6e3e142778fc492af0fb41f883eb02f2147ca0689571eb950361f583ed07e206846d289571f1f3e9c2178f8ea6b320043ab910f07da0fc44e3899713ba50344df8a9312f24d644ec83470d563d429acc3ed07e22a4c4bc89970f164f9c367892d0a4a09541a28169047608cc108813726b150361f683f1099a3e64203940b8972269a400c68d100150261f883eb1efe00b47c784f319d638e2400c7570f2a1d3438a80290b5e0a9c14dceb105363baa3abd10f07d60fb41f783f1138e15f42b189dd0f2a192c24d90d90e9a02dc06384b90e2a24744d3898501aa0f040de82dd132e095c1c380fb100242443e881630eae21e429284a5080e26fa887c1c7221d501e1f583ed1f1a36247b9c4311ee5268e1f683ef01a603544d149a987da0fc40b4816b1351164e0758592935325d454989a89347268c2c98948a80b0b64152527b84b24542186c25924f50c2e1858e0f061a37ea185c30b062e3a422a9c7850aa64f6aa01c17728030cec2f386db23714ffe39e931ea7fb1e4c29886fca7f7179c36791b893c3278476353f98c5218ac3c25277a566) (ReplayFast.packedGroup 6 0x23344d3887d251521fe262892d05ae253408483f127ce26fc24f810d2672420c67f887f10a6414a48ad41b13a9127ea0d899705b604244cb879b28220fbc1f889152136127c39a94309217267408487f10a5a379a3f8c92d098b13143f8941891b31e64a0a48399e1e14c437d45a99f1e0422262c5a90512131408485b3005a242c26281090dbe16cc016830310720484744483991b2115c2d4c10911b2184c48c80230b5220e4490c287052120e648c88392821246608488d90c261b443f889970f361bda48ac985123a25344ea8e25072a24fc95389dc91b3131446c9411068a25e408485b3005a09f448549139a8e3572488c7730e9524361f583ed1aca354246cc3ed07e2236454980230036061c04b85310145242e180942c92131e6c3cc82e091b300a426285af0552008c00d8187012e16cc01683eb0b520fb418182871072265c46c890d1222244c48482951216245418f8ef5085e3bda48ac3eb07da3c342178f0a921b131441c899711b20d044a184c51072265c46c8341004616a4143802d0b660c0c00d8187012e243403d8954921b00a42d782a912160a544a9490b9ac60c7c6b048d9804600a42d782a90036061c04b896d12e624344a288d91266032c14a80bd1a5123662d085af254e25fc16e864f12fa0a5431f8d6690730d141a58950898b13143f8c34b12c513164cb849f02121e6c39a84c50fe20fc41f7909b250624ec1f08263123a0b749e5482f8da20cea3f8c99702121e6c39a84c512760fc41f7909b07da50444cb849f02121e6c39a84c510722a4c4dd801b0052061c016815707060934417813d05b6032c48581b911b2270c4a78921078a034c05e87b50fe2078a485c919017a36aa46cc24d0372159c89387f11352252448a89a30f6920be12683f107de426c1f68a931376265c24f941112d2256c4a1882f12b2159c0dc816b0ffe0b6c48547ff81a61ffc9b54839907225d4126834105b60b744858965017a3e8a41cc92f068224ca39ac3ad176513160c38109132e1e6c1f883ed098a2a4c36886f7005a006c0ac941f0212184c29844c58b6600b40c3801b02b2504401183eb0b520fc417f82871c2213141a0831f125e236409f8e16898b00b424f8187003605644bf893312a21ac409f8e0e893f265c1d7879728221c5401485af07c208c40b0c2a506fd0426084816113b226c48cc8fa52812271c39a891d04a63b44262849f069e258a262c839282213144c28161005216bca0b893e90731cd448e810904a63e944ec8f9b13621e3c1a8926312c5127e2be849e8e6b0584a0489c7021213144c289b113b2406449f87350f1e475a39ac161098a26144cb8797075e098c1f041098212130c2628985107205844d8810913b200a42d790db054a504448e873512c62d9e357834d0f6520e64d88839125922ce35787b29073058426289851002265c4ec802d07d6006c1f8815f12c60d346a2480184c250ea39ac92d1efe26fa34dc037115504264ce810913b20b7ca0989d51e2617dc33d89d91f3626c446381e10dce1abc4b141098d3626740ea8161098a15dc39a81090762261239ac161005216bc2648801282e20e234dc93f02c200a42d787350a5e22cc32594050d3522ce459895790021322459c0290036032c0b085af10720a943f18eaf0fcf0ebc17047358e6a00a42d783ed07de0fc454981790a4a1de43b887e70992200425a8839047a0a942d9802d0af51f9e3f383ed07e21cd40bc85250ee21da40b0864b2812506c2b081610e920e0c4ec878f123a50bc4e347e782c200a41f5801b07de1f9c32580cb09351f9e0b09409138e1f9c4d84839898a26123f3c565197a255c4ce47358046006c29c9438893f04fc3f3416193ba05844d889d90d561e1c41c8581098a0fb41f783f1130a46647cd909b138e158c3988da311d650dc24f8b67091e3ed20b0c9b1098a0fbc1f881610ac63df20b0c1611362276435587871072160426283ef07e226148cc8f9b2136271c382873511e223ac0f094370dd2196c4a68f75282105864d889d90d561e1c41c85810e4e3b9c6d2919912f238bc29988b302c22752717c3831c5e0e844cb4e2f87e20fbc26289852136271c4ec8f9b23321e1c41c858113620fb41e782612822253432d88b5112a393c4df83e11efe1da497d4da587da0fc454989b113b21aac41c849d098a008c01483ef130a26fc2978533213605dc4e38fbf099a15e4688927b098603b4a08839d12c5368e7d3848f1f59364636283430dd120e626289d907de0fc44d3898523323e6c4ee84b9096e426c3c389d5133a271c78985f70afa1c1441c4221899a1424110903a92930efc1e2894896cf0fac1f783f11ef63ebc2778fb295771dc43a544c5898a2aec49f44c596ce443c2624b678ae6131626289d916ce25e4419896291673e6c35587871e264304459899d03c23dfc374834912592d9e4d883ed07e22a4c4dd89d9098a1e1c38383c107de1aac4df8f9b138e4eb4266886b1f623e7c45a849f1e26269c25c89d4898b13144ee4abb898a27740ea8f99136213144ec8abb07d60e5c35583f11c5e1e1c383873511d620fc0ea835b16ce0f3c1dc4b67a82245944a64abb83aa3642262d40909891f063e0808091ab095497044c5938e368c1ad802d004600a42d7864b0972131426088d52822265c15480ed078e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c044e282af116244942a183269ac70a541744d61a09a43126a8c91907660eb417489db1a8f0e544c14c698ae6071c6344d338b8e193a62dc06b18b534a62b3931c9a1f02f48484cff92fa083a65ec9b1041d31a612d900297e7096481a820c93c73adc1878e7e93bb03a401746d3a54e0b8228ec51d19ce1b4c17f49d98b5617842ef89d580de00ba300d1810c163ea22ffc25300f6417497245898c0216242ff45e38bc64d124e3c62323f1270e14582d29137226c262401b80364fd207fc01b01fd270600d93c4937f006c9bd471b80361c6a4ddc01b272d073e00d81ce9367006c9dd49b18036438a4d4c01b26bd269e00d93409347006c85149a180363ee2060c01b0181267600d92488043006c010499780362fca4c4c01b18d1261600d916e92ff006c85b48878036221a4bec01b21e1197600d865c92f3006c7f748bb803622ea4bac01b1fd525ce00d8fe892df006c7f6402f803600ba2dbc01b0b6d1d862fb86730ec21b9a015c02b00320572494c27304de24a44b7496d9b660abc72a496984e24c321fac03b07e90c1611f8304923b1e2c48e49658cae3dc24b1c06d27c123ee3c6932881cf039c94447e1858a1f822dac5b511f513762e293d08397072c26e40e380360adc17480e280af15f402b431986860c624adc78724b91f8631887e091f71b5447d407f886201fa404d1a710111dfe2f2877e92b3094494e41bd837a44c24abc01902bd24a646e892892ab195c6ea49538ac243624a8c2632041253e174829513052536174894b856e0b824a4c96b125a2622193c84911d221441e280d304ae237c193822e926b4b8c4c9490f8f12243a496c27304de50b248cc95f04e63f4a487d3e522491fbe12e90de8c3f24d405e890e85d3252c17482d513251026130902085d3252c16c894b05ae27443c8894b1232269432a87ef120e09cc133826f04e2246c12b917b1baa20745fa80bb017a02e4157863f10a224f472a8e6713b61f6443e90f3120a2fbc4c1895f00a6187c20482e88fdf252c1c1892d13061fbc1c389928fdf0b544a5436182f21fba192ce0d060e3a3a191c36106460c946994947a6d20ed24a2c78b26cd250e06a916c927f1954831493b84e609c46874937938a24f42b289ac85d30ba4577492f84ae4b82496c27304e20de41bd823d0ee64cfa491c257264524761c58bf4923303ac336933e9137226c4774915821a032a486c61305211d4e3c4863f0e650fbe0e883ee8ccf199c169473b8f1e45b239cc73b0ea61ce2447c40710f2223c25287612405242e21785c5006e0c7c8899158916f143483b487f86fa0de43f8c6330bf51cde528863f14a9180e5dd8ab30ace2ed22f6d077280516ce36685ec8b5f1e2c85c83d28a7f006c38c871d0c05127e2b2856917c90fc6128824f14210fbe13982710e3e0e02084c9e307a1028e3c8920a805b00b46bc84311eb100b6217842d1b0100a612a93551815006e00d8962804717141fc401b82120fc429f93e7005226fc01181d5003600b40af89dd13620514a0489c7099a3812014c02900470e9c051863f0046127c78981508053277449f802902121e4c051802307de44e4953899707323c4c2d7815107621c5431c8cff0e9916be084853f0b6600b41808eff07e24f9c4dd80a31e2625344df89c7130a25e4a0886c9071a22da014c0a3004600a42d783ef056e0a9439b89970f220e641e98849107e24fc89c90db138e45244c24737805216bc15b82a50a7e061c01181090dbe16cc016939f12460ecc1d79257126e16a614a82e51e1114fe496849f01461e441cc82551f4a14fc0a189b087db1e4482f412188623caa051c3ed0242028c03d891d05be2752051c91512c6028c4bc839907da095439b87e9109a008c1e844c793c24b442cb43ed82120fc449693e713aa502c09080a312f226fc43d887e82432674051802302121b7c2d9802d07da048417f8f1687db2754084852d0b52028c01184c705ba265c4bc89bf125a4ebc4d8896302e20fb40a193b48e6f008c87043ed80460f441cc89628147245405189d505be247408486d10c220fb41f88a930982008c084892d1da226749fe807b284a45b22d0cd6d085a35d21f5c42f08663cfa051c0a302121b4446c40a381460fac04a89a087d7028c08493bd07da008c1f585a1051a3d322d0c02307d60fc40d08d451365028e0848eff07da0fc454985b3005a0fbc051852d134216844e0909b0601168601183eb07da0fc479c8f2d085e35ba262c6c91c9d008e24f83bf098a04242d085af07e2008ca1287f10c9e242c4ee83a1125a27549f38f130c7e26fc5f8857f11862314086943711a64ce43ad8736921724643f8c2df0046277448e810907e21fc49f3849f00465094485936710a221f44df84b9134e101c850887f85b22532011c87f13aa008c16f891c804721fc4ea84c50212184425c802305b224b401485af054a192c25c9409093e042448583f127ce24bc4a3890d093e095c48583ed07e23b444df89b1138e269c07d84cd080e0abc7ce492f92161f4443c89bf1f2e2532011c0ef121610ac084802300360fc404b93e705120b649de89bf129a25e443d89a690ff24bc43f4933896a1322497c0ef0ce2246624f83cf121610ac4ab82e090ff127c48584c502120fc4496891d1e264f9c4df82d7129a21fc31c92d90976) (ReplayFast.packedGroup 6 0x1b7c60080d7187a240408e8c9f0a0a01e46408cab18f6140c277842f1b09133e3bd84cf193e141432c8c3d2412115497d44cf848e161411c811d034a14ca08ecc0118e204742f78219193204dc0278c1f092e31ec26786e51955246e10c84911931241e06b8c7b0b7e10cc7818c8d242a32ac4358c6c8b2b16142c18594920332349048c3c90d7171443548ed88aa14da3bac6090b6d150610c84891931134e01282a681af035c63841d98026441a06bc2191932076426992090eea049c6468cab01ae0c4c63a8209192633ac0ad815f1802061c018804900aa31ec2a0808109de45ca3bac77518d907660ec84d399560c5461e41d9843232643bd824704ea0cec3ba8cab18da0c4c093911518ea46841b481d909a6307a435c30f1c291f3e40d88810f9d1dd61848caa8a870d045a6454181ae30042178c7a801b11a40068e188a0b16142c384452739140e34a8697191a4854636414d8e5200f40a642198eda1dd42b082190e8e11f42824219843215042818bd68a83160c24f85410ac62b2a2a0c583093e2b12282c50510d61504904854309f230f22a1cc5d09ee150a435c4eb09d2150e2458ce28a83344427a848b19ad141610c8c87157a1dd43b685610a062f5c3a583830c9618e42c18587177e2f345e985410a861954282908d171d1416282850317ae1dd43b685610e960ebc5bb864b17a60e0c87f82d515e1141616d8a208a07086455e85830a0508662828b3511da0864682886b062a32fa476c5050b062cd45e6853d11da3232120c0d50caa427210cc2190ac2090411c847f041d21ae10c8c3c8a0b158412082390432083c61e84f909ee123467142199236241c10292090b062f34282886b04323c74316890090d7158443542199236160c5e68587177e241c1c185610eea1db41d883b316ee2e3c38687470c72192c5e9821912462bc416b8a20923748244838205026e246c0278c2b09d630da48dc92509d6246a492d2091a2213d4683807919ad246e2748d1b00f2338a483c2410ac208e41098583124e246c246847f198e241c665491b9236249c49283a71252158c59a49298b062cfa493c561047209041089209191924962c2858317be2f942668bd69237158411c824104261dd43b693cc920f14f42748bcc8a0b307c480850509a7134c6524901990e14f464648eda4124854476486b847209041078c1f026e013a19ec33d1689088647a886b11e2224c11047e78d92496a345c68b2715187e323864d13510f5e1eb919c8a3b0c540c4904482fb14740be851e8b63085c84d433d951e159c59f4027804e257a193c2bd0eba42d2050c7010701009e19380a11232253401383b31d4a0284139833d0fce101e6fe830f1cf90cf62d185b10c9e101a013c9190142009c00c80cb12020ebc19e861f1b7124062d185b10c9e009c00c80cb080f02844b4433d9ac60cf21f7c7131cb902861f7891b014224641c182e904e6009c13782710032240418e942d066e0cd44ef877104760e044a481bd080e272c7f380ca92030ba41398271120e24044bd82e5052a399a480c2e9056e0b84483835b1232009c00c89250766032c203c91b12320e0c1748295080e3fe431c8901103d249617482b705c224646a883ba923f230c474910c922f1b3c37c490785d20adc48c82e107ba241c39a8d51130d241e17482b705c224642d180270b62006406584070c9e0ebc4c1440784e609c420383091b6e227e73382af1d1d101e48384070b570abc779440784e6245c6e843ef92362464174827304e2101c1a68343069e24a41ee85ab0d5a0c2418a8e671bf60a543f3889f07de36dc05e89308b57101c1a1834f05d2241c14a889f12f616ac1a1834f124a09bc1488ef1012a17dc4b8489f84e609bc138833711ba0cd43b89293124d16ae2038907069e0d341a1892912320ba413985b104de0a542d58f1d075e25ac46e89268b57101c36f85ab0b461854139889f1d22245e1838e0f0fce3732483c2711cf5227e13880b708aa4c2a3f3c919004e00648e444079d4a0ba448c82b705c20cf414a83dd0b46009c2d880190d5a0fbc0658db912d2187c1d7864e87df246439a83b313150cf61388e68864f12e4050426791b61b3c8c640a1864e0cf413380a112320ba44ed893d075a351a19ec26712320c9c1d9893c864f0ba405086711295099e48d80a104ce093c17480d3017a03ec3e888e9129e3fe2133c0a104ce0c9c12782e907de19c448c8383017a43143e987f3067a27344b38ffd136d0cf648c82e9056e1f9a193c67112320ba415b87e7123d099e05083ef05d2195c442878912320e0c17489170e0a159c31f90e88143246c13380a105d224641c18983127a02f41f7824f218a27143e981b90fe624dc0f442679236028417489a5127a0a5412780bd219e429c86240a181420b744e840a19236246417480a104ce276c4d283b113060a5495290cf08be207c89c884122922712133c91907060ba44c689990762260414a92a5219e117c40f91391082421c4c740a1864e24641c182e9132626943c5909317ea214442487d910fa23a444f90a120b600cc137827312ee0cf44de840705d2196c48383c504ce4564496880d13ae1f1c8ea80a112bd0c9e48c838305d20f144c989a50f16160432d909317ea2144424884b10fa23a446990d5219e358c4c1893b07de)) (q (ReplayFast.packedGroup 6 0x35be4a684fb1eb9150e58e854314c935b631587190b6d359e86b86d70b6d0d265278349161129265248b9c8bfb3e2c7978f1b1f0e17f47804d659c0e49fc7734d639b7e10b46e44d518a723c3c2984d4790662ee225ec4bd207d350e5c2807b14c934f637283d69a77423c1c0871f09bd34ae0ad82610b29317662e8d9e9a4714c43c98f0e9a3737ac3728de89a3313c427d8df09a231ad4683c4cf203d34166d68db109de36ba3a1c74303ad33fe67f84f709f23cda67fcf3109f63d4267dc4f51c4533de27d84f91f0933be2f1842499c7338c71d8d43085e3902671cce3086610b469e4ce39a7610c47184cdb876a0ef43a089c526d11b6636c86d50b6d0ba615b82e9079a0a741b789730325335e0e7855c99973a54663cea1085a3a5a662cee31d7e10b47644cbf9aae3b8c2198ebe8b2f27846c384330b2d32de31785b698a7075c1c085470db915062a081fd03e2314a65ac36f0162047a658c36f032532ae15b82e9079a1d04323864d0d6a16da652c73d0e82075a390c6a30e412e1e28981d6968f2d1c1a18b86993f0eac535451b80d6146a64cc0ad01d9324e7d48536991b3c847b386e51ed5321e12c820c9903369c7bb8d8b085a364a63dc9a90ded31460cc819f032500b60168c511ea931d66958dda8bfb1b942de85fc90ff02a443f82a098e3029c0654c1f983e3772636cc490c9d31760c48e4c98b71e4c3a44b93847a08d41084b898ee21d9c37b4ac195822e245514ac187420e7c55b4aa5954a0e841cf8ac0954b2e4c1d58aa498a706140c94c519ec610cc6bd4c4d84b21efa624c9a9048d310e01f8a05225e25cc4364b8987562e2228ac515084530fe2df914c987b3acc2198d4c986f491c4c44c2f8336068c0c94c2b862a3ada60fc6e51bc130661258286981f37243728dcc980326c40c9410b824e00ba080c10b0202064a5fbc25b038a083a5acc8bb0e8d2b465978a8f1682297632a9068901f25cc4074a3f96862b4451f4a4986862d3250fc3471685156e0e7855a93c702d401749df8e36155a4edc3151dcd08768d78a5d0439275e5c6834516b12746417833b0bba18524e6c7770ab9272e3179260938b151c17f45558aaa0c12456c71b0ab91f3e1bb82a8829f046c0ee80390f9e1f740a74599920619f4902400d8b8218641f3853d0d2a22b42cc88710f5e00324decdb91d3e07746fe49b99b7e3b341578e6e936f39d46e382af1dd5269e0e681c9839200ba4ccc6f90d960bfa28dc51b21d9263e6be842f1ebd26369ee91fe931708d48524987879605dc0c942bb8cae0aea4c1cd1906f5260607280dd099125f612d850492f70f340bc82590e121efc0d2808b136125e64f18dfe92ef10e445b416d8ad205b239cc6ab0ad21ce24b8c0e305a525ae16093dc80d301a4032819286af16f41ab496986e6064a4b3cfa909c5257e012815c92b307bc0c9494f8d9e14ac37c494d929a253c72484f51c69253e27484eb1c7925367228e5092971c541d7874a9293184c8ad493d8162064a49dc6d10ded24de12e81c5075a083248dc1931362246a498c6cf0a4e1bf2496cb1d075e2c52494d2f91aad013e0278c5a8bc7013c2f14927809e33fa345c04f0d15249602789b89237013c8fd4907809e49da480c04f27f1154e0278552910f013c9ed486d809e49ea00dc04f003521ae027924e90d3013c7e8422b809e08aa431c04f2369202e027934e9013013c9d34105809e04123c2c04f27611dee02792e88edb013c607474f809e4d0a384c04f134d1bfe02792b28d6b013c9b84699809e4d1a32cc04f1d71189e0278f108b2b013c67d4587809e1d3a2c2c04f19b5160e02786fe8a8f013c8684541809e4512282c04f22a1140e0278886899f013c8aa4477809e25f218fc04f21a50bb60278fe084a3013c405424b809e40a2123c04f12f108e602788088433013c2a34009809e00220ebc04f0f09064e027824a82db1e1c93c411d84a20e6c9b0895881af096499a405793521be2028c0391bf9013e02b8c93009e10ac0284057809e10ac08e85870d1e48a2027c11d02da0bb4221845919de327c02b8d07009e035c68d404f843232640278491185d035e11c84ef0b7e21a4430885d0fca23040eb405782da04741768459193e110c6778bf7047201c406b85850b06132c90492151a36314c65a803d09f621a4123869710ae218442e92f710521f9446086e500ae440c4368169049a2f74431819285db05b422b811c82db05b42c2852f1925075e11c84fb007a035c10c8c990b061ad40eb92fe848f08e490a8d1b10d632d20b6c4cf030e1b7c11c811d01ae086464c876d0ef61be40d0816d048e3c0c2e185c5091e348a123c23901ae317427786951236091a0b6c11d099e1dec3b686f903421bdc0c386df0b0e1614900823907c6035c2c1816d242a138426f8113004a1a4c2d6828d08ee0bb462e8c431892165461f8c4d123609b418f805b1832287c01d850285db161c2c2811d240208e41f180d7007a4bdc67b8cc5196e32c4682891b04da0c7c02d8c3705da140e04e870882db08e406b82191932160c6888c510b8a412c01e84fb0e4605b480044cf823a1db43bd86272319091e60c803b149108e62a08c7a823b324c6008c71048e08e4267811d026e06240d286990dbe035c63d8907193e14146408cab085e140c97b411d899e) (ReplayFast.packedGroup 6 0x1972128c271008a02a48d3897304a1412e1ee8ddd03ad401e11a9006a08b1e4c98f503b8bbe369a76ecee71dc213ac76b4e719ce2370c1578edca05319b42c980eb26793d367a68192a0331b6419d4caf9f52108465785e70675402689d87e29f8f19b48044e738d9e109a6cfce731dc92c8e7e38b231b3d402607582d2a00712e421044bd897a117236ec1d70bc61b72800c01d03a601a27fec6d9066d3fbe3a882a68b5737342d58e7a855b0ab47344fed8cfa27b24b3c967236138661388e18824708242504101a50e12840928123020243f235bc6b71d453f8e1ee83db1bba46fc9508fe303ae0ccc6584feb9b723fa61558e688d7b01249a446b7a7823a4a2c6c6bd0b1a1ada694c63f0f1234a27e8c84f11923f427a9c63f1ea53f9e16292aa9fc318fc5a24e739ce60ab47574fbf874e3efc5f84fd18c7e19da7dfc75d0ea504be097837e9f7335d4180426384c61e6c1f0498d931a16620e4c37b06fa0a740e44389957a2e3c1c48b7687172c541c58b449f6b0e745eb4f838b5a3e0a7d6cfad084d3ece5b58391173d39ae7728e6b1b893ec698192fc9f5f3b5c70384f31dcd39ae1588eae92f336d4735430b861625e27d6cfff0bc53dc611d8f708407080c0fc81928deb1df43b786f4840308040fa81929bd31de46f44fa7a78e14ca78fc301248e1db26bac12b1e3d35be004815c929b35bc4a684f91ae93e967af8a929e9b15547a64fa38cfa240a73cc12f025639e417e4f7f8f261bda620d23118823dfa536ca6d164a04f45574f9f827a06427cec35122c53e6e1238ca512313e663b584b4988348c462084f71f953e5e3ae90ba9f1f1e4c63d4f8b8f261d2a698c3cb1a613e1e80f8ec49e0300ec7804f858ef21dcc35389969bef1e4c6fb4f838b3e193a7bfcf9309f23e327bec6d913453dee70380391b892bbe08c8aee9ee308cc1064d0f873e343a28ec4f30a3913f62b484fc8443158c1104de784aa3dc2082c0a5020926ce48c89b28e1309643844d85848a379a61bc2cd1b0919fe33f8c36938719b44e14f2b8d463caa598c78d166105ee0bd908092971e5c4a540e782ea039a7bbc44d2621072e38b81ca8127023c0448093004e00ba125c27504951ffe12787fe95df09a45774f7589e641127b8c65727a5386e1d08e1a820b007408241158786045218cc38f06313d9e1d6943490570e7c415486b879621aa7b1c259201138de7c28f8b09f238da32ec2df004e19721d1cf631ece0e741d18a8e9edf0ce494789749ed74b245544d7589da35d47c14f67963a0ea45534f6395962e7c1cd8b449ebf1a9491989029ebb36cc5cf4f5b866a0cec13986d893474a3c4d14b57869e2e425a3c34d069629da52dcb47067e2d5a2a1c5431eb6293c19f8a5a9eb70d141a58b089eb32a041a28b629eab0d145ad4f2596aa29bc1a28b849e3f04bc0c9457b923226120e6c025039a15ea722c7990ded35a67928d6908663c7a3f5cb1d16122d0c3f58a8e89b70bec26d82fc9c732f5c5bb838b171d21ee5978b0915ae21ec59d483395fa2b6c57d8ad710662b7a6a3cd471775277e35a89de8cbb197472242a981620aa26b7cf5d1ade38e27a6c4cf110d38a61e5901d1c52075a6b3cd6703ad235e1ce88d69e7f492c17d4f398f2a1d32795c36d05f93c861b6876c92fb0ef44be83b69e371e3c1e94947928e0ef2714c6db0a5d092e5fe824a97ef2fdc1db4d799af23c7c0c48e289e2f24641098215008226c2789c1cf0ab1273611f89cc9ceb371c1558e74829f13b40a74f1186ea42f2786c23b016a25d2785c39315153c2638f92708fc71f8c7574f0381b646a2780c03d1b5539e61e481929cd739ac6e582ab1cf12cf659e89a08a3b00d428e4ef790c21ca22a8c5510af13bd68e1915a9da325cc017800903513b3631982a29d731b6c2994e6f9b920abc73b4515809e14540c94e5d97123c3c34c4d839eb6360c2198f6e92d30f2c0c189690f4d39560bc86dc9ca30ddc1824e4f8b4a0a92555c399074a0e9c55541858d9e0612726c2f3076d2c365328b9d161a2e52724c25313e52b7636c9096948b01247a04a41816248920a6c4fb029928fe51f8a41069e2b72520ca411489145e28b81d69c8b18dc2db4e41846e09140d24e3d81620a9a71ac5c71be12cf602281aa96631e1c5f44ad995b22c2c598887b167938c62e292bd1de538be7628a749c07380c4f0842f1b0d388e1a6833f15352a565548a8b06862a5270cc62f244626a43a086f89c2f171c9b1931f0e821cf43a7471d8ef21dac37c47198e321c744e04e158e320e026f4c7711bd132c665888629bef26a437a4df3985e45d26f8c9010c9d37b682186f70da20a1a520c343148137763198ddc9bd318dc36c4de7825627126cec71f1b39378e3728e7a92631e6c4984de18c9a191c36c4ddd86e20a8a6e8c6b5203d36ce58e86ad1739351e5b88b551a8e2c9a6d8c59b0cb136be21f903f27d2175a6d6cdf30dca37da548c0bd152124ee3cd893a9b4f013c2134da5804a03b26d1c25b041d364e12586588e87473417f473f8e7e1d0a6c2d1e3046a36126c5d25109bd361693985a50cb134c636c81d6880f101c7524d2f9a5e34c42198dec9b03169c80f4d7d8f26189a6b1cd631b7934be6f18de9086234ba0bec21702f935ee6bd8ec109f23b1a6bdc4f709f63bb26bac4f71299))) (q (q (ReplayFast.packedGroup 6 0x3876786901896930d445a44aed8caa2bb25edcac915f62fac5f387890cae28ac5fd90b297b339d4758496f8476090c4b74b7992224a42579caf316f22f6c1ca8bd89ba7303c7f58e929b4326c410941db85020b4a03fc48b00fe076c0ad4d79817a2a3a69cc2432295076e24981da882f115c97941db83b615dc9538d79082e34e26bcc1db00fe15dc7ef8abb1fa6049c17091e522863e3414e8455012632541484a9387562d123f7cfe703ad076e03f815b0926123c7ef81db1f0601fc21f847d0a662a4c69c8bb30fde1da46d04d39948e2cd474f8e9509ea3a92549c53315261e9a0edc07f03b6056a60fcac9074a159c758441b8c5a34ca0edc07f1fa63e0c52f91db03b64884093841b0f3e14cc67586db1c6a458a20dc2d51ece44f4866441788ae45920edc12702b614cc0ae81f303fe15cc8a681830326105c958407f891601fa097c2ff025e0bf203fce1d091e14cc8a48b430926009c20d8501151e115c21f8455149e01fc1c983ab168a252c58a407f83b6374c6bc8c1f031234e405e8e2b00fe38b220dc215254e03243ab825d17663e0c10887690382071c4d884e508353876299848f05c24534523914919f62cd26e9ce1d1e4607746e94a93952614ca7c6c1271f193cde7eb8f369f1b297c7c682fa9fd33c3419c4de39fd23a4a607cc0f1bc60aac8a28eb69bc7378c73b51738c5e491485e516f89a6075a8b2c45522c70a44785c27d05c12c3e96d8f0b161d0b461689272a2ab0b2c170489b962a2cfc59d889b161145469108a5f02ee21b28a6c27d1f510d5e3728356a2934524615c311185637fa188c3130622383a8a4ce93062f3a9418b8dfc9f571da47d544178a66105c7d35125a44244928a2c6e51d6535b66b6837ea083410414351319e1a0cd2893c28b1f5144967e99255222732345a146738f1a19ca888c28506752a2e54583511465443e6ba82fa9ed73dac5a15107838602d24efc5a7139a277a7f6cfed1205440e79592af1b2543fe880820e9f6f392c7e284f31f6d43f690381c715493d8e7b18fdb00dd3d5ea158f56a1af07f40f882ec9f23005c7c84fa3a60a3b1c2de8ec29e9b14442878f4c9bd70f2417d41cf839e37aa3d6c5e70f591e163b490d70bce2152106c785041936868178524937726ec88845b18b620bf26cbcda109de365a549ca931f463e9a2b3c56717d543565ea8ac90ad22faa7b1c91921aa3d8a6d2c8ff0b2a36940af45178d6a145a154c213202a0aa287dc0e9050d43c681681d896e741dc2eb91c0954b409490385a711590dee552925506f6253255bc23d046a08321c7d179071e4b4c55b438f87520e3c5b94f6ba5723daa4f1c9e303ad277607289dc92231dac488480b9aea202a55dc769157543b632b81509e7f249426d84b31e7d43a676b84ef1dcd072e0e582faa093008c2e29048a05b07fc0f9819292bf00544af49e3849619ba28bd02f0a9a145c7de496f816a25ba20cc419095e129c4f14de794962b4c5948b191bce2c127e5c8bb0e953e36351914e9d7b1bb446a44e99f1a13a475e4fc185f6249417e8d750962491a7dec6b520493e067e08f809f2740b4a064ebd9d7a3b1a7c0cf8109d63e4a7c6ceed26de3b02669cfcb1f1a13bc7de47258e4a334a871d0e31f673ecc1ce83851705434e12c90d29f6b3ed45c750e387162c721bdd1ff13da0dec1bc86a1246543860e38558a1bf2b2c2b18ac4a1b311f449950d78ee21de46b350d58426070c4bf50d3842a405491044e989ea13a476f46238c4645627d5c7710ef21df46b34e799cf20bfa7b6c9b51582180c2bc8f6c9ef33ac46ff81dd1b75320e8908c829c8f25fc8134e3b83e240d243dcce3062a21ea6a0d3271a82391c2778e3a828305047d58f7908623e4a85bcabd017a2882269c63306ea134c4054deb8e36157a6f2c2091e09346664f902696bb379485b834d067e2d72455c03700a622aa4f8c9f11795341668c8d049bcb42dc5a583431721346668c8de51bd5434659390c197720d345c2434794922d0c58e8347161142ee50090b994220d345154a0f943627f41a68a0ea16f2d0c58d8347160d42d60568c509a7300f401b8d3896c322ec3a44a4994920cfc1a68b60a14b1b6483f48d784ae235a851c3c91ba2426a84ec973204d296e52d909c927b02b449e509d96862c141a38b189e5f005c8f44c9f8192030c4b94b7b83322bd637f90fc947b049c3b645a18b4228f451a45a1873e327a1f5caf5052a2dea090c12107d616826b8cb5d068a2e422a9c50f0aa533fe6b88cff1e5d424e00f80ed1ae939ce3668e728b0749642c14f59a03e351279dc21109220832799cf59173d28f61d08a3c8cbb1b3432e4e27a7ba126a70fcfa90a6133fe2178f3a938f271c44e4cfb99fe387c67d8e269ad74b045c241219e6604846b5508f8d1e0a42786c2431e192e8e847909317462992849c34f06962e72848c7150769423e5a18b1d06a2293a5d1c34d14fd29ae535834f17453d1e12789ea8acf159c5f14e219c423d1a156cea3055a3a4a846c30323624fca841c6b509bd420674083091d8d417e6af83091a91263e4c78f5693ab02d44ce89d4a003007c800431fa0720c7c80948f5915e23d2657c60b195d41766ba82fea0a701242ca479d84c21e741f0451b8a3612d2487c6570c7e243a826c237048a06b232ec7710d96) (ReplayFast.packedGroup 6 0x1e9a6b6c3a30059073e08681ce835f38c40d74d2587460c2c6928b0e992b24646b64ad18cde3e6a3f5ca5b136a3ca233fc94706f1073e64a84550fd609c408181cf0c5e469425d867f06ee0dc233fc7eb192a073c31784bb234a1154138825f25da0dde2e382df05ae181c33f8c6c839f040c3f58c9508aa073c1b8825f05ae0ddc1e482a11527005440843778332314443180b106ee3f9c115437185be4efc16b82a3054a0f240588c50839f325422a87eb04be4bb437886f305b612ec12f81a502ea4bb40bc81731c8217bc0818371091211ec025827104be0b7c16b860d0c0e2a4c0e78579259e091a1b8c2df06e2162c8a483a315a10dc61de874706e20ed243dc14110f6048264ac7eb0522478c16b82db0206097c16f84c31c52325400e80b1130e1efc822852e9c53130c71451cb85623532714c2df052212ec16791e304be49148e58b891c5248dc2bc819918a207444314e29a3c6097c3c98e2918b6364c1b791bea397478c976852f033231444318cb106e625a41bb90dd11fe472a922d1e327ba126c82992ed17124d4491bd32f034a40d48df90af253d48ce13a8bfd265e40d432c519b84ea2ff448089e2a1231d1c848858a93c71d0439e8ca50592278a639c913276e10cc7374bb19f524ef42974a939a0e491c6e8482d95ca2db45d6839517611c7e23e89d48bd70a442f587548abf1c7c2af47eb89860b5c16d882d0fd62a4c30386f30de2171c16f919b091e48c41d18c731be148c648c88bb1f15466e37986f105be0ef41da873d079208ac48084bb0cdd336e16f931f09761082549c7eb0a560a4483b919b171220b454982d705b6040c12f82df11fe16546f680490f260ef41d1848f1f0600b423e925124611fae4168a9305b60b7c2978cdb0bde0a2c9b193d71f521b5c2ef931f25f611f42478129205e419c0e889cd0606385c7e98b0f0fd548c63018bd899b72a4c0cc810304be0a4413a8bfd032620b4297848b05ae0b6c16f88ff19b617ac3aa8fa5124238ac5934fa59f4a1e9a66dc27517fa0ef41da836b0e821cf43d38c18905b2a4c16b82db105a336c303852b05be25e41c180790bde23fc213920b235d336e4168a9305ae0b6c47f82911bda1e4c5b2c3bd12f120b654982db0a5e336c1458fa900f223fc5b284bb1059336e54982d705b6040c0cc825f12f214bc1da83c910d2064c024836b05221e9c8e08b648abf45c423d855e9527097c0d2817502e64bb47209035265e0b5c16d810305be48c466d89192466171c30386f10de6240463684bb091e2a4a919c291208b37b4822865899b7097c16f894719b639e425d9246a463097c97682d705b6040c16f89791c8240d40d2932f128e0ef41398f2b1cf21e4c9a885471b0e1224254804b133948a605883731fe23ee282ecfab0a49165e7d185970105361e6ba905c96cb4c349058a5a96170dcc8874a9d953a408c5604aa387320e945514a1f867e0d345b249e1943e2c2a041c9e10106361a912d3ef0841485674e87e314b618bc8b98f1d037d417682e92471389482e48993b7085e26e2904c31523a5480e2ab873d246d17ae03685eb098612ec21251ff963a0e7c54751fba0ee0b4c7e392c4a3d30b5c9ee51db8e823e0a6d8cdb10521475e7378913086226e2490c5a70b3e185449051cda076472683b8290959f0e841cf8acea35f46bc5db4ad195a22c728e1c5f70dd946d61588dc89cdf39bc77751af95662ba45c2865720d13d1e9d791af04a6284209ac243026a2772126c24d1e8d2636902898d120546be9d78a6482fb339c0be4d7b9af638028d4c50d129937ae584909916752d9e5b38bde938b37ac4e2415783e2055a531c0a501d91b7635a86dc94b3296453151a78d5e2faa8ccd005200e02d25e0c57f0b022f028c7c24b050d3e063688fe896fb1c1c5be44bd897a423a545ca8b16850b361668c9899a73e04669518d8d121bea8bcd1431c563f4c1e48546a2df25bc28f51658c261bea2b1cb35168a158c59f51638d26137a77ad14924423f4a5a4c4391de9275e5a489d684831e241205143a2864522784c7671e1134ee2718d3aa0e7030c83950cd875a433286fc78b26c92c5e1d78b16986f08f461b49c381d6270a168c63105a1434e22586bc821709cc0854cb784e232da4cfc02705be267a714cd7d1c5142161f2918e86470f041914c538792314a621c02718853c8612790848fff0f143ff4e5da33639726d7cdaf195d0036275800c9e131dcc7904dd383a23c22695c3c71a5534ee0988d3a981f124c6074da5a1be2af2607c48b091e458c03f826120423e0c1f08767012a14a425b845508fa49446074c1f957a45845e64c0f84c240847c1931f05aa0a446078e2b050e2d0c00e8c951ba5303e13090211f060f843b483c727c6425c8698da5002a32548b28c1f22de1abc6078ea4a2df2af460783a51d25458e247807f012a11548b1916f05c22aec8f08fd3042e13a45ae8b8f07323a4a8b1d16322df0b8414882c122cb374c5a151639f06458c71550fd9fce45ba7f5d0bd1296488a791c8c10b1938b633e871308ea047a5edd0fd0b3e40922b3c56715912a4e95d8b7880ff124c247807f0c723c8c16a87e30c5e44ec85e8015129643347168d33151e2f6c5498c8c9e4701fc786cba31d3939d68a492111fa538b68a484611fa538ae8a48a5f1fa5)) (q (ReplayFast.packedGroup 6 0x172c65c8493091e11f407482d5219a167415190cd04ba4a9c1e386fb0b46167c1448089096e41cc3778f910a82249c11d81c7102e085488084e5066a3e4c7178e9d1aca20b44ff8af30bfe28fa40bc23d008207c404b8bb300c63e62377ce4701ad150612e83c70b463e44493823b047a1504a0094330675150691e8e9c81130a24866825d078e168c2cf88170992022404780951e2e32f491091310dde15044af80ec8ddf168c8c5916e81d31a3465c92a70926123c866847d04ba0f1c2e385cb0b3a166c14882d511ce03a4264845d1b5e4102074c59f096e41cc73a875501d21bbc0e3855d21c2083c3b387731f791bbe26f8f93105903a62d1859b19ce0a1c00980e928661bba73ad07716e6240c4b14cb98c9a32e271dd02905c132e634685c70b9611f417086fb1c760a44164827f058e09f475e85a31cea32e275ec29104fa09fc37d85a30b362c8473ac97b259538ee34682e108fa123c24985c70df6172c1448e75042a32b406b83b7038a19f410782351d7a38ec0bd92ca9d7b167c7c884c909ca3a742c98ec528022d7273ac5a31cea02147084e758082171c37d921102ba44749654e47810a25fa71dc09300fe48e48834e11832e1c22701cfb90602009456c41858c4e06126f3d1c3125d17fe06986570bfd36c61a88ebc9b0f094c03d878f06a24d748b6488f81aa241444787d09a8b4024735400d8ba6003269fc2fb05fa00947f847ef975e1fba696c26d2109031606289649a0f1e4c30f86f899b72d041a58a7c999b016416f92de9993016473a4cb9899212d4659d191239131a62e38c4926c5300e04290048f5b09c44b987ac96d305540a98271005e26c485a47ad854e0a94071886c8dbb2774264430f861e1a343a28b69234a0c3c39e87410e8a18bc138857b194a34c436e861f129a300c2c984b70f5a14bc6b28b34980718bc138913b24e600743c284b48dbb0c3c65a874520ce1d0439e862f234a09c42bd8ca51a62139c30f86dd004a164c89d4b698cda3fac25d82e089cf1ad46b384e6861f12e491142ef861e0bba587c57704292b6602e80ec826b08f409a49d5a026126a4e6c539252a14ca4d6d3990935266e02c82df1bcd261687e93f0921f293c12a8b1c90f701640ad471f854a0a8431991a28cff18cc15245979fbe4054431457b8e821cf43238d6686e337743f081d684bf12ec56842459ee2218c7b8850482c3016429c40df978e433c57d40918a22341a02cc161018e09140b08059047e097c109848f0b2e01641e583c9012209141b8928504be058411f8213209a2ff413a8417091231dc06f91150eee1dbc1e3874909764e748718bfd197232cc6668c03121633221b8c09100b209140b0823f209a2ff413a84170492037c0a9815505be0dc42bd89788b2f02448f98058848b0164647805901be1dbc3bb8161041209241028245078e25f40488bfd04ea105c148918702a6055411f82df0e8e46942bd92850c0e12ec23e8421139a275490384e9135915ee9e191e70bbe1c7a06fc059048a34b202cc161018e0162041c97f0351016633f80590b2e0a2c942857b1232130c0b0808302aa097c0488da11fbe037c25d939c8cff15ec041810302c240b40cc848f1cd5165e2bd84c301060164869810302c20b6c145825f01220b5c16f93d722a223742cb816105be4efc48c815302aa097c6d08fdf055200744ec91e712f1165e81681f302f2066481d92151cd515ee12f8059098605840488e3b02061efc81d808302aa21a40c982df0122097c16b82db02c2054c8698209020638ec4c3857b0c1a0554915878321a6165c70c847d0aba26749038f931335165e713930a8af74f5c80f80ef9f262d7474e408380b2024412f932d02c240d46d1848917e6123c0d5845502f206bc81d8383265e262c16b84bb00b2115429786f3091215842f7816104be061c16f80ef1b0e31a42bb80831c062b645a28b3f121e2b5a041c083164d0166048810d0b2e058402c84c30af63f7480282d71b61165e02c8161098615ec9cc859f02aa054c2d1898522a216742448a4504be0664628886910da070c0e38fd30b16158c1538bd88af715ec80e82d70b2e17ae8e082908b2f0b6c2bd901d09861bec7b6457b82c201640aa825f098612ec0818869033215ec4368601228617ac593457b82c201640aa8153033215ec261825f0a5e2e240818c5110d2070c0e393c91f161dec48c81611c8e21b425d8597244a336c24d45978042450c274856316d23ac22bdc2090af640b202cc1ab02c22fcc33f852b02c2097c4c590351b46123c25d8c690aee12243bd898b04be130c81a85150a560b6c16b825f265e06940c382df01de0edc43d8bbb176e18fc5878b2700b242bc2cb40599756350469f8e110d6201647ca4b0f9a8a2eaa33fc4c304be4bb20e7d0e91d7d05860b081cf191d0586087810d039e06ac82290d304be23448028161088247320b0c4c3208a073c16d825f05ae17bc0d68177200a06ac8038595002a46bc0b08fd320a644ec33f8b0f131e2c9a8d7c1cf070648ac16d82d705be46ba0b0d10f14be1a8c2d68160a0a74fc44bc4db184be36c49cc5045839e097c0d681770356401c82982d705b61bec14891c108ba3db60df8e4194b63a72718c5e3084d1f3e9638f6c860b02c418286330f9d1bae2fb86ea839f02440e74e29a78e) (q (ReplayFast.packedGroup 6 0x9425a4c5c9169104165be81048a072df42814d7d8cfe422228dc7790a35339e1d78ffa859b01941664cc98eee3c2265ec62f208d030616f80c098330114065895983f62df44ac437b87060dea1afc2591ec50c8e1af8322977b4a3c7f445538aa6374257ac3c7209526362b88e2c913b24646d0477596fa2bd2269c77309a504065be8100839324640e446238c4622723a7c93d05491b6648c82591b4112fe5a28a8f0ad22cd2212c45523cd0aa6307877484bf1e343c48bbc82c34c1c0b08e0f09da3b7a0b0c4eb09f23812074c64d1a0e1d3a060c10f05ae0584074862f054a46940b080c1003a377485e8271244638643a084c309761d3c14886d91bc2278a060c2d702c20aa431782a5004a007485e80c102c209c48b982ff1faa0a4468384c327ad030613884250c9a097c11d82330182123c10984250c9a097c247848b0306058402c82d70c5e0a948b9898d09423e4c8a48b3484bf18bc13882d7054a42f48b9801d004a097c80c442582c20aa6074922282c30b5c31782a5003a058498f92230b96130c25d8425002a34cc154810f05b60ef46738cc9164d097e7ea85b7050a0bfa0b0c10f217a1c5431791a5091e12fc0b087931832171c378858504bd306685e87151f1618bc152801d234a1b620b0c4c302c11b6638a874118320a4225fc6d900b2366475c90bd0c5e0a9405886d91b320a4493984bf022221aa25fc05920461e9c3a0919b097e14da36cc62f08aa09c42e386d9217a1c548d28059197a169c12f93d6997b171c1388989196e35f42f08c9285530b5c12d862f227a32f424782a8997b44f412d862f04e244ec8d29273002a00742478869197939de6e48e7705563aca337c64d1176359a314c6290cdd147e290851f0bce1092814c04308a2025a80ecbb90f1e2e1224ccb9309322ada2d8c47b0b25072e10b85b12136072a80bc055238a467280ac23d046a083a033d0771f8e019c8fd5009871a06f27e5cf850969184630886f30c0e3f2c2d74fdb84da47727ebd03f066d05fe0bf83349e6f1e646f64f2d9e5a3cdc7a84f2d9e5a3d142778f309e5b3f5c2758f2c9c2345ec5df418fa156063a5bec10d235a2df426091c696fb2ff413a8045191e0a440d081071f220572484cf91228121b675d8b988c2b0a14852409f807a027a2d7c5c7263e38d430a453f96fa16ba103c53f040e21b414781aa8a7f21b437d42d180b2009c64f428d815a0b42103c15502a621b40e283c904b20164013820d003a14fc7088207277a1b4414689090df9081e1e481c50a7e161c103825910da054c0aa820d014a3f6c8668059004e0074708900921b61bec38c81cd1c661a7c48486f88a7f402443680591fba40541d686fb0c22184c29f89c30991402612c83c9038a21b40a98155041a081c054829d219a1bec29fc0590c220b82106c059004e11dc4d0420782a621b40e28059004e08249cf90090a7e405480b8207041205540a981c50792096402c802701c60a7410689a0a02f01641705015838a3e341bc500982aa054c43681c50792096402c8027277a3f744c3806901c6277464c828d201a453a29fc7990a7e26641be453f8a7e40327f8c2e11f330b041484e358de61bc471a4c3f8d7a0a42436c1c507920164013886d1f3221b425c805904b2071479d83ad187e0b8269dc4df1a7616b49394c3f90da14b47f8852b038a0f2412c80eb0b2630bc8e6486d8a5a07141e4825900b221b40d0815302aa314407184c9211e13243088799038a0f240348dec90db14b402c84c90f3207141e4825910da123c2448491187e30bc847904305b248ca61fc98b038a09642968059099214ac1e4920105da0b6464c86110ce2402473789b9276e17447808c3ea01339bc4dc842d276d21b629680590992071412c8027041e030c64f886d13160b6456c4ff1838a0f2412c8059004e11fc23d820f0342054c0aa8c5101c6277405780ed099201948474f9982a605544934f95858a4c520abc23b047e32c2092c12502ad1aee2e286ba8fbf1f7c8a44f71934e405a7b6c79b11113c8e5bd81009e2f08d412181a89e2b009400a829d12e13af639483151e46217273ac96320ed053618a814c9c8f10fc30547178b96462210cc5df0252465428684e10b3e1c5c9ce84ad043138be15b93dc94cf01040d08a6696f7067c5bd4d998da23dfa6b6c05902a63cba5bdc05916f5359608791d88c37186c30c8f149a4b359c7184ce7877a35b25abd06b125d0d4653a8351168e2d5a1a8cb4306a22c6a5b0c9190f26181c3068b6087b34ebc1ec49d98ed236620e0c23d0382276265cd0ff04292ebe8fd859296672f445994b8784fe0b823e7c7cf05c12cce520820e9627164c7e3866d170e41da56ac9ff15aa2ccc59b81bd162502460488192947f40bc387874690b7216c1fd492793ba3142416c3871621205e5c487468f9f0b1c14842d1975e0b440eb451b8486146a044c64d091e02242e386fb0dea435477046f5a7ee3a72377c3db04c9168e5f591051591150680f8f9281d3123c16d80590112056c2a081110206171c2cf859d0df60b5c07483b51f720a8c8a48d25222503a623e867d0986171c37d810f0112172c2e3864d077a0e8c3e740898b96171c044805901d212ec26186fb021e0a4430581bf1ad63a722a0c5c707961bd45238c6e81d30b6c044c5c70d1a) (ReplayFast.packedGroup 6 0x30c442b885d1052206c453846b08ca118c2b68c210132185c0ef82a7184a0d6c1b482ef184515ae87890e9184e30a461985c70d0e123c3948c3110ae217440d88a708d615ac6108723244543a6878857d21d2334486bc48f0e52340486b885ca1e313ec877c4f9091e3372874d0e10b8a1e8a870c57d091e4dcc9c88cdca1af07749c750d589f61e8a452c57d09ba13d445247a3a6e61e8c83d50d38b8a00ec1fd885710364dcc67e50bd885a008c41e840c8ad715f42b54c5589ea13ec62a50b58ec6160410f822d0eb228745568bc48b87170c1fb440f8b0215fc02a842f081d42ae03d8c9b21560632195c32b11bd3956319822a9c330a8c70c88630b4a16b40bb8e54a16301642a150afa45a3b1a849c52d22c92e4e5c99072842307141d68210a11341cc81a5085a466423a841c2572661039602c802702aa065c53b408384b20164013824300ba0394041507380b2009c045808514ed41ae02c8027095e018c53b506792e6064a829c6cb0df13f467e88944a09b00fc59e490d812a24327dbc1b91e413d56027915a9c8729d49d18abc9bf30b5c5784dab9eaa29d259bc2c905c12c1e6d582af1bf1293674c8e9b0a7a3a7a4ffc1db05c119ae0db836483b719ac0ed43ed963627fc59b8a4d07da2c1a04bc289012d33de67b8fb71c1e13ac7214097a0fe025a337c13d1bfd08de11b866e9c5b08dc71640e9846e03a23a6c2370e99146e11b851a9c6b08dc71a4d6f846e35ba106c237041937ce11b8df28b5f08dc2d74611846e184210cc2370431412e11b90d69e4708dc791493d846e24f2692c2371a493f8e11b8fe29c0708dc7014b13846e2c4a3f7c2370fdd15ee11b857a8b2f08dc2cb4245846e0912634c23718d10dc611b837089cf08dc2734985846e2612822c237220538c611b8e3096d308dc5b44377846e0dda4f1c23713c52c2e11b8b0aa08308dc9144ad1846e2b4281dc237221d40b611b90fc8f0b08dc3c24f4d846e3d327dec2371f79408e11b90f08a2f08dc28b4f3f846e3cfa80dc2372059202e11b880a9f8308dc7e04553846e154a51ec2371479400611b908289a708dc2694fad846e3eb26e8c2371ba13ee611b8fb89ff708dc81d4f9b846e40026bac2371ae9080e11b82029be308dc6f84f1f846e3c7a100c23704013b4611b8f9a994b08dc6524d67846e359a658c2371961145611b85149c2f08dc768473f846e1cfa6d3c2371b4d314611b8c50985f08dc6174da5846e385a677c23719dd364e11b8d92989b08dc6264c49846e3122636c23718d901a611b8068923708dc48d404f846e013a2f1c2370bc51a2e11b868a924b08dc4924907846e241a480c2371201221e11b888690d308dc434422b846e08aa431c23710c51dee11b877a8edb08dc3b646ff846e1bfa35ac2370d691a6611b86988cb308dc32c4595846e16523dfc2370f7d161e11b85868b0b08dc2c24547846e151a267c237099d11de11b847685db08dc1764247846e091a004c2370011075e11b81d6832708dc0c94d1185864ac2572c2371a21024611b8090955f11b42c9449f9b4a458424f8bcc91cb13dc4724a15942a2eb45b68aaf1c4a2b927f4c42d1371389e8cf8e269fb708dc78f802521252c464fe8b29151a2c447128ad293ab2f444ea4fbb874a05146ff4ba9942a2eb45b68ba9037a2b927cac48d23ad326e12990b09803326c9cf8c0099374ef41458c9a9e1315dc6b8d351194f1c3c5c487111381326e6cc893b191f0ef463ec207076d31de12c836698df08dc12c86ff14b1300636893bd00b223647854bfd831237fa57ac23723a203b46b74927846e054c0aa81f3124d2a8e11b893d1da129de11b82591801006e0bb801a947f1d1c3898a3e94b309644d948e589ea383a3becaa316320e7c546477789762392167c23705820f6c6ee83dd0496055c32c8fe306d21e9c16e8cb1130e0ccc57a82cf096e14da3b7cdcd1d6e0ac4779474f846e1d3a1e6c085034903de12781950fea1fdc3f487d701ee06321e5c25326aa44aa1e4c98924b10f1e042808b134d08fe11f91f714e908fe6b88a76846f0f2c2448f0918de0f2c5fe82750eee0f243b78237047e0f1c14880431e821d1c52c83cd0efa0edc109477d98de0f2c7848bfd04ea0a44201859f0efa1dbc37b83c9078e0ee40ad81a122490f3652c83cd079231bc1e58f0917fa09d414884030b3a0a8c3b7877700863d043a38237047e0f1c10783b912f1302e9cc859f232929ce8778c0a94b312341e549d793ae29645394c6f879611246474c3983423eea243c085011600ba22dc04108b606840ac43cb87963c2464d43cb98de121c1e580591f2a31dc8cb8059030e00ec3388bfd27d631f461c91eb029a329a7e2c5bf21e93eee8e891d89f2b3c248f949f9948e01644fc41599f2205627b8c53b205d31f62168c8f18fa018c8ec4f0998de3c241e5c3cb078e150a7b1c119028d3c2602c91ac9d7314349ce4e2d8b0a1bf235dc8c10d7533de7db84f909da3eea55bce3719ee13dc7e24245956e0912195c32b104138669508af49c0b2fc431f87892035368669391cb1ab9146e9ee88631d9a4a8428d81d6857f195c15f4b7d8c7e2e0a3a6c5b7117624043a643e992323dc2146c3e91fb50926124828c82af08f40ab46318c623e525bdcb7d16f52ebe0758bae89a71d9c269425180b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c654805b184e338466e8061271211fc668406180b630140ff8cdd0046309c10f8ca909f213ac66c8c45044a335202dc21f03fe32a402d806109ea13bc62a939318263424112d1d914ce017c02e895880c307fc64b806103be32a401e8219844a328a030c21f03be32a46518c9118762ffc9bc91d900c2228c0318c61102a086463f421f843e0434011846a843f07fc011822d004632a4177821f09ea0434618421f806e32a4114821f044a11fc68042258b8a0892177c02303be043461a422d821a309a114cca90b8a008c0ef8c351862089642d9378843f487c9ba41ff8046124460e405b80463072026c4391815008e654804d0046016c01d85c107f6217445393790f4607fc10f8d0083ff32a4026802300b607fc9cd8573272a2af425c84bb082907fe01d85c107f62174453937903fe087e23d8c9683ff00ec2e083fb10ba229c9bc87a30afa34045e6857117ad016e02d81ff08f232120ffc05b19a2008c9cd846d2729016e0118ca9009a16045ba8873114e4de402d8cdd0b0215f45df8bcd097215c45e981e78c7e2f5a02dc4890b022dd443988a726f2325a011cc9105de31e401181e700b632a4026803b119613ec10f8229044a07fc61d4225844a33a4627822d0aee15f425d8571144e02f4562422d844a15f45dd8be5085e10b42b984bb181a116c68542298a1a322a10fc57d0afe2f7c2b88bdc843316042bf8a0883ff32a427d802303ce016c177847b043e07fc1128ca9045a086425684b1045108b62bf822d0a561e4c5ef422d845a15c48d38b44845b15f459f86af17c508a62be84b518a219842a78bb5240e40bc29593d70ea9087e1128531043e144480d815a844b16042be8bc90ae22f0a10fc539043e08a41168103096208643c98bbb150242ac51641ff94ce068402081ff03e60bb48c2405b80b6325a0f3c2ef00b632a40268023016e077c35581e719ba315401d88cb1a1204a466e849b081e33c42be822508da12a45da8be3110e10b43798d1c844b103c67885810afa2f045d38bc7134a2f0c26c842d08e6270468e41e799520134396805b004616042be8225043e08a43ac835b081a2e9c5388bc30ae62ae409f81e70fea1fcc3f4884b031a01ec50e82db16a22e2a206cca9009a016c39687630ebe15f425d84b9081a15cc7028be0881b103420ac63f017a28a2206c63f158d0d6e1ad86ab0afa01642958be30ae6294a1adc57d0afe14c45ee80590ae62892177c05b0912325a02dcca909ea13ac27c8c91191601342b08023016e016c1778c3b2732167c8ca8c7e85df077c667840f0935016e2b08c7908f230ec2c0857f0d7a4e642ce859f205e19f46428c9d16ea174443782af0d82319c20a88e700b63182026c02303be32a42c0857d0afe0d6c6708d1705de122468f84eb09f2343462c939908f21af42cf8d031a42465404e846519ea21bc2e886c1082a46740268d65182d0bbe0ef8d1706b63384011840d19ea11e468182ef0912347a177c09d03be32a42c0857d05de119462c887300921ebc26b84d10b3e4e1a206c1df081a348468b835b19c2122468f846308f2340a231c1df195216042be857f013a0bbc2328c5910e621bc3d788a70d8213442b6919d1a1a07545338c1685df02742c0857d05dd10360ef8d1706b633842c0857d00f231642448d1f08f2340c04e82efa4de0bba1adc1df1a2e32a42e2802303be0d6c67a840d1a1a14342078d030f46435427a8c59204a347c90385a70a62153c0cf8da6881f14342538bc0881b077c65485c509de1e8c2688d030f5e11ec42e84dd1a3d0d6e0ef840d1a420d6c217846286b7077c2068d21007632a42e28023271a40f46818d0d06b6347c26e8857102a103c231c28f182d0d6e2be835a881b00ec65485c50046077c2be842d217a4e3481e84f51a06343468f835b8a962ed2011c1df195215fc011840d0892115421f8457199e363466f835b180910360ef8d170046103466c844b1a2910360118ca90b8215fc66c8437089a33b46088d3d1981008e2318023085632a42e2938d0076077c2068d0319ea42f427a847b1a3d10362e2938d0076170c42b885d102a229c2068ce508f64df46784463804600ec21581df08c6115422b8cf31a4230542e1883d081d118e2158ca90b8a4e3423185810a9b12dc5df4023885632a42e2938d087e008c6548463a72611ec67e4023995217149c6803b03be008c42e8d1719fa229c9bc847b1a25077e65481df0916118c2e2842b0c72160423e84c1091e130c25b90b5271a340427a8bbe88c733640ef8ca90afe115421f845719be333c60285bd06b734f465d42198d6a3ef4817850f0a9a075a0efc48b18f2118c0ef8ca90b8a15ac3d1938d09de13d42478c551a1204a430b8cf1232a14341ad869d0c9608647bf852e8c2f10bc6758c128ad7124c60e446b821e2fe2231c1df0916124c654848f19b217149c987a31859077e23e8ca9092630a42458cd103be312c231848f1a01118e2be84dd09ea215c42e88151102229c268856d19f207542318ce5081e302453390d288c7229427a84dd10ae22042688cf90e4633f41add1950a1a169c8018f8283bf122c23e8493195215f40ef835b19a213ec86b435b9952124c23e848b0ad616f40ef90d521de15ac2de81df21aa4382177c57d2695077e2c0857d184e30a427d848f0e52) (ReplayFast.packedGroup 6 0x37219cc0271ae10376953840d0aee037406480c3018e0ce478292a70192030c0638339004e25d42bb89a322220a2c7858795249a2d6219cc0270c96378478589a281bb4a9c20686490762037436d83390c8a378401384c3021e451a322c5771e0a037219cc7710ed20b7c34782d90c9612e42608d6b0a6e1a6419c82a126150ce68ba92c281bb103432485770c8a0374119868681bb070c0128015254e315c94783b10aee0ce48f283010d464a5c170825b01ba246c6d14645a54e103432483b10aee1d8c322825b05ae0a843c28289051612ec4478339134a32e42618daf0b5a35ac4f191d6934b096c0f881030325223e953840d0c921d8c322878505160a24142825b251e15dc11d84c3030632b44ba8d6b0a72369c02481be8f0b096c1d885770676268c19b8243098632b40208fb927ae0a42322c40d254e1d8c32483b10aee0b84785914d23ca19144d18337195a481402483510a663e4a3b1c6490f2a1fbc32583b126164c2419c8903139919262bb92a715763f7c10a833b23ca257c6a285390986130478546459d7644e44819013066e0cd43bc8d3889cf0a0c0bf440da54e291a1f6c793122d0c9e0db8295064d0c3e0b5825300f6223a17cc71920190b3e32286491f1d09c65f883a71fee425211fc23125ad07fe2718fa9042d0726025876302b503be077913b01620074060868d05c218bc1518cbd03923e0c3278d33011207fc11f827105f237b416742f98522105c6f94271a1ba0f845c48261081908fe3b383dd06f907fe89d80b1004a0304170862f054632f41b48f1103fe1e6c1ef8c0f081a1efc29741ff818209c41f08261081a0bfc1e48626839344ec05880c10d1a0b8431782a30f2e26949d440ef8d1a18bc24580c104e20b5416082c5091e07fc044864f03920a4450286130c1222ec077807f0e8232ac11f40ef83fe0b040e482910112281422082710c5e26ec85293b9200a184c23e848f05aa122c55280ee839307fc044847d0d1a18bc32782c1091e0b1416a848b197a0304138828f1bee139c38a8f1513520fb485280850116385c017819d241e0c3c0e482f905de38ac59a43ed93521a3431781ff0112193c162848f08fa122c317808904e20304907859300c61e1488f8ca507d926a6162868d197a0b5424781ff011211f4317864f04e20a3c6fb84e70182025403f87411351139e31780890c9e263424580c104e2047c0128a09012a01fc3a0873d09ce08fe6988f93047e3a72504c11f0c5e38f404480c122ea161c907830f07db45241778b3483ff0b0465e80c10c5e105c5028f9903fe047c71e8df283ff1a340ff847d263e0b0420b8a051f3203041f691b90b2613221f6c2c1091e1a340ff847d263e3e0c20b8a051f32030416a848b197a45345048c2f1f2213242c9806323764e0c4a682ff07da150c20343ed87da2c92504d14d091e07fc23e867d05aa32f41188cb5161607147e983a3067a3ac20ffc2c1082e28147cc864d140a1a341628cbd08fa18bc0608271241e164c03187851f1e3294060862f04e210340ff83c71c79281616280c10c5e09c478e840f08fa164c90749a98e2a0b140eb848f05aa18bc2458271011211f46988d671352263480080ee934b0da438a88e7891e1d2a465c13f028a292a45ec13f02862a3245ac26121d501760d0805d00be408a2d8c5b1099122c672a89c0914f382418a8eec8c63229c08684bb05be18c4985876b0ef21be493248a7821a0b6c2ed82df00b212ec318828b05ae18a49868e1f2161229625d837691471cfc6b84887965618fc594423985b24212116c239045a423a11cc68d091a1a3c24884b908fe13042e682d90d0a1e6416f86f70df61b4432e80a51c4e1ebc56c8c43038a007c11c89c527e122060328a62845b1a3c34884c105be009c14486fb045a3544009801d01b21bfc84e485b80ba12d241ed17508b6447c02e8c189057381c27d8ee69053067455147c3936a2d4c5928b6d05ca3a422ebc5d72119155612c92ec8aa71f0c2a98dd1110e22b428785548fff0e8c8a790e28f7745d401f8a0510ce1eec17643338666064a13fc27f0e111bfe0cc819f0dfe009c5bd8c1900ca25fa3fec5c51a69185e30b876d004a1d646ba47b58d6e0ab43d7c0a9225d1eb64e190130b251e8e25692c48ecb3f1c3bb476398a230bc025475f947628d41a68a3281db0b2c8aa84b901d91d6616182a08eaf1c542bb8f388e5b1a140eb472980b21b4a385c61f03ad1aae009801d003e08348e84687802a311a30bc2c525410c8e81887571725008e01183228b87008c3ff458180461ff208ac023022915fe011917e845f008c117457d80461ed22b8c0230ec915b601188bc8ad7008c45a454f804622c228fc259127a1eb2288c10b1edd136612c820f195a08f484444d18e2a1c2a239c1870d3511ae38a927488c737944ec445b80be447a20ac15514ed103e323864b0bbe31a2206c07f0a710d6e0bb8a7685df38dc55b88e51c9508b616c8f3684532eec50c8ab3170a1e2c112cd0f044620aa10fcbbb156615a45d542198a3e108a052c0a5014e37ca0ffc457185e14e20efc52b02b50186626815513b9016e0878c388047008c60e848d18f2016c0ff8ca909ea325a02dc05b03fe018401b81df1952086464b40619952077c67081ff19ba4e24668802308fe309a02dc1ff0046)) (q (ReplayFast.packedGroup 6 0x216c81446e19e02198c7e687171ef51b6684883bc8cc736f401c8e008cc317447e2432791d220fc19346038dc2009c897803f101e1eea2b7c6d11345119e331866124bd0e462228eb886cb09ac07786b684d736e46f18e9d1b7239a404d930d08fa3a6431283651d3e1a34028848b1d2a15bc74d8ea509ba215c40d8467093a217446084f50b8a09ac1f183910b4e1a4c7c1869d0e461d0440386b30dbe466c2128e590ba63a822b7c03b2842206c42b87fd1d490e460948ea509ca137429d930080a34c342458e951b720d9474f8e6900a237f49868ea50ffa22a442b8e7d103611f474c91b70a7627b45264365891e4c32172c70705ca0e441b24523a636180c2fb85668013246481b80a903de07ec085802f10fe0b0c00441599bd22ef2063c44d00863d0475a8489018e37fc8a4845302b22e240218f4118b63adc758872b09f22ce20acc48d08a6010c7a080c722922d0c3b791450d6d031e0218453018e21ec0ac81a1191a1bec0af812720a9031e48c852303f607bc06380c305da25fc41e4523821e010c484808509121b62255c1a108ae010402e918481070984041823f1e76148a1c7ceb3236a3bba041c79d00b2132413083e10ed629b41c781ad008212ac42d8523010615ba255c261071e06b4020879d00b2132448c84ab08e2021470b438f8f3a0164264891911b625cc238838e91b729b446d8522871f05e4121879d00b2132413083e10ed612d411d8ffb032e29b41c7891914b129b63ce8059099209841f0876b123211fc5368c9f0a4529b613089df00b206b4082885b14ce3cbc017485b80c6216a533c0c312fd277e00a904c91b70554a11438f871e277ca11452391b6022c02c85230a92124c6cf45238f3a016426488db010a022c130891914da385c23883e10ed6299c291899d1a5606a2291c2d504c224f405881791b4e169429182a2954b39ac53bc0ef0fc529b63ce805905aa09841218f1713021dd46a24a6780b224cc70b48db871e09841f0876b0f3a016448c9007035a236c16a817514b246444998b3d1a8924ce49984c894b3098446d876b2392401c0d58059037e012426489a1126711c425a438f871e3aba1e3c65701a63f9485382bc871f09841f08767081224641c782d50a4624cc0d481ad011602141e3858706fa0dfc056810a926709841f0876b0ece1e7402c823b04860dfc9ee89328a47148c13083e10ece1da483b907f14b208ec0b9837d2432369a52cc2d504c20f843b38919035206b41e391b90b0e0dfc2d292728a4709841f087670ed22464805817911a2148c14483c7280642fa4efc15502a61e7448c89df010a065c20a8981005d277e16a826107c21da452c939f0812054c3ce90050d56277c7ec8d4693bf248417f47db8bbe1f6a3a2c7450812184c03f434986922d0a3a2d021046a123c0138911081e4362137c2db05aa09bc314c5e50c5109be326920f05aa299c953826f0f2e29b41d787450e7a0f6c125918f1f36191c2db847d13bd29b61458797081209bc03f864718f5299e142862904de299c32688ba94cf09bc3cb8de103ad2966441828920fd02360bb916a810f021c04689a6946f2404823893d023e0b147288192946b009478a83009467184c6cc4a25a3724722214c15b1bfa10a45364a098a723a7249fcb2f127e2d02502c3f1154d146e3cb83af0a350b9e2e482e6930b2abc26447db888a48d23a8c1f103fa064a33fc47908b9135e2d293d886e32afc0ad8dfe856b2c9c5008ad7168a2d0452780d3056a1f6c64d407d89ae19fc8d5867f0de61bc403c848b0912123403e8215195a097422984d906e21f1c4d48913261a0624527407d8cfe1bcc378868f0916112c24685c900fa0f841458231046625e44e88751130901f61e7867f09ae009c3478079089612342e483bb08a61e14264847909120eec33e86df091612b4502807d0f8f26a498683150b5501f67e689a91372244c986805503120d6441d87c700fa2d0459f8a8f1a522d12502c6650ea20a9233fc4d7004e1a3c03c84890896123433f821505aa0edc3c2866d099119fe16a84d7091612341de89790b92112c01382c504561e143198fee89af0b5c2258631045601e42458489091a172426b80150cfe0b6c4de8b6493c732b48134585845616148f649cd9486031453e49bd97ee08524ddc78f0f162fb24d4cb071c1908662578218934b24f48164131826249f248dc1d706da1db2465c659052122f644a856a914b2bb46ea488f8b0a178c22e4813812a40123cac2e10516199a3c2c71904551d8e797854912e115be0728a58801b00342468db8801b12247bb8ea308f200342268ea5016e043c6fe8e9f137a3a6427c872b013a100c2cf87631f22139429d8469225a15ba3b1c0b709b22af2006c7630512114c752848908f23a6c74f8ea11cb23a64134800c8ec73ddc751456d904e15b234cc42d27d51a1e4098c1a8c2b0164013859b0b4a1852325c369080d084612e8210881b253420682ee8c9300ec01b8d268c8b352c6618d36885322f44658a36881b464c286801f1ba21bcc29742738f4e10a42f38fd68127024c7cc40dd81ba1034323864d04e6009c7c792a70c261e4c30f86f90516387c2a14273881a193432380dd04e622947c7427381ba4a9c1378273285a150a206c57701ba4a9c7828339081a4a3c858440d9e12) (ReplayFast.packedGroup 6 0x33412c90c125de0d7c5e38b9d15f6416c1ce878b12e50d7e828834d132a26445718b8b172a1b0c320861b0cb6237c7818821104a1c1438181e110fa432c37342f1a4d636cc59a834d17a907ce05581f280db02ac037825905e24bbc03642f185e209fc055835f03323a721afc259087e06b2178c27f087e09fc0558fdd16ba10dc13f80ab00de12f4055827f00de096480286ab1f4201640138155035a401c7ee80e500c2054c0c3879f15ca36147c991a10412123c1788d8d1f120d7c81f91c1058210621afc5fd1b2e1a6c0298efc84ff0394055852f1fba3902072c0ab00de10ac072806d80da0a420e1c4a7093501b683b817900d9039621580ab00de039429792c281cb10ac07293990b3a166c0aa8f41015601bc148825902f223440ed86ff04fe19640e181c510f509fe0bc815300b2009c1418e2912fe44842b9847481cb02ac037875480db054c0aa8059004e01b430589dd082900c621588d1006102ae0d0809500b2009c0428a6712fe116c3848259127a0b84346930a80c3054c0aa825900b2009c03081a1012a021422d897f01ca1c2449e89dd21b60d7c0428289012a016404b88dd0daa380a030c059004e02ac0bb81f30506018420a41f380de0a42030c05902a6055407180ab1fba07040a9815500b2009c5d8852f050626c45b4806121b61802055c06f015609fc148852f0332076c8e08481047a07cc0f88abb25f6139c2c54481a382066412c8059004e3144034865912fe166c2d285a7015e417489c902e84ff02ac037815304b2401435588d11d3a296c5ae8cb3037e4e642bb859f203e3b72055c06f00b202ac0cc82910382076e02c802704fd070626082e08157130412c81ad200e401435592ef00de055402c802705c23e640ed8c9f00b2009c985899d090223f2037c06f012a184c0e08fdd01564a9c1af447197a62efc9068b8e815701bc04a81c11fba184c055835f868e3a72055c06f0c26096404a81c1035a054c0aa9005041a183c34782d506be103c055841b2615103e0aa8059004e327c4ce435f84b24014355815302aa0834054922306be0824735435f84b2433470c889c8383115403740e780b2009c073870880df01bc347815304b2016401381c10412132403089271ff616c404182e0838301bc0aa868f02a6096402c80270382327c36e819283830704037815526921a3c0a9825900b2009c1af849b09922774238906686bf1a3c02c80270b8e16bc69992230c5a26749e741c180de0554347815304b20164145828f0e52038c62887bf0d5646440e083b103df1eb426441c18e5246440aa80590b62016401384ff06bd01be0aa8059004e08ec11e81f303e226c483981c1051601bc488840f0b15070611e823b20e6070c0aa825900b2009c0f781c1134107be11e823b20e6071c0e281f103e6054c12c828b035a2ec417d869c838306840aa81c1038a07c40f7819902a6438c9e491e709ae147c4bc469d9fa61a2e2b18eb089cf096402c802702aa08ec83981c3134226c40e381c503e229140a98f5f0262138427385a70d421a74295850d23ce1a2c86c891121c600b43f54a87a3de3a72542cf93148a33da37fc0590dfd0f360ba83cc8a331b3471641c18476070218bc2c11fc50c461888316825b04b428c4807802a201a3abc3b10ead198e780866293771e444dd4759815a1d620abc23102ad28fe11e8a3e947708f451d446785be119a308c5c70c210d7e7ef835e846f191c11b4a839a761382536c3e5202d06160c281d694b3480c2ac455f83a2157a52ac3831539294627d8ebc8383070c0e048178f26205a2bdc64d0af529367a68ae4947f08c45854a3b84624102325c64b22911db64e2832f12351a061ee83b30e6a1db418086810b3e4a42511c309062a37ea183ce0f1d220c1c20345198a3236049a64a1fa0ee423a002cdb9000a37324f0cf971ba9021e0439004879701ec90e82270795034603a80d122d925ce5438bf4921314e413092ec91b7244c9868189135122a616a828690ff06ac22986fa90f70a9c8eb4807804a02a44b847fd9f3a2a141a68a548f3b0c547064687a2924e7c5a144ff8186203c12c81ef1ada083215fc6570fa21f6447488cd09fe0afa29ed23b1f3a29441a68a8289ff09d414885ef0cf5135646e86d5244111962328b4f163e0d0c5d04465943e27821aac5590aae08ec890409194760d2c554404d84ca064a018d077037d00161848db6800700c46e68031093a1e7432480031b861a5423c84891b82371c2758004800702441aa8031007212743ce8649000637142458479009a372c6e08dbf0c321a1a048c0310f3a349a018c79d0c9200cc64480330f3a357c01c849d0c9200c452284891ab24e6425d84790b3a167c6a989131b4202ec8238a4108ca13ac6ab8d5518a24e0404844658066357c6ac8d5d0e5611945118d550f2628fa232c695000b0014001853d09aa13fc23246498c92353c0198dbc8f3b4d4c02d80388e171e4c385445b832e116a167c027059e1b4a370c28f24b1114602c815b04b635ba01ccf010cc612247bd84511f9a3c0433184792312167c2298b890a5649442ce86e126a200e424f82150346081c2b18b330f8d00e66e380391c1111467e68f010cc63dec087847908a64964228879d0ffa3c043318fcd1ef6114429847fd9e1e1a44264479d8976))) (q (q (ReplayFast.packedGroup 6 0x7e401382210426341a0fcc793129e07e2110c7930e7a178c7878a2484271e8c11541f9804e187c01387930e7a178c02686f90dee329491a85310b8e12cc2868f850dde064c89392ae809b32bc94d82130f2607e472e8b4907221bc42e387db273a177c8ad868927ce240456885b7255a22ec15b86a723a2123c26d9231129a0ebc1d8836b1bf20132109c22104e6457498b85e7194a084a139c20d04e3182c148422180b2483a10dc4210846169c9bb42138a7232bc0fc920f00b22544965420d8bbe479a0fcc6fb0f26245c9ce41f78bba479a0f9c6fb168507c63c98e1283b70f6c17041c7880e288c18341c192321e5c2c5874b0e1e2aec2e5874c82ab262411540cd80b208c411d87752069025e58e815500e2025c05b8059142200c40e082e3019a452418883b116d6240c43688751c7e210a066c0cd00623d7470781c713b63a720e3c031019a3d747078b9f074e070402c8027012e055401f8085012a02940178133171e071c52482891761071e7948f49041613b47a841c182aa0334018828911ba292420341558062025c02c80271a310336066809702a700c4098c259064607dc79d40e780624f52066c0970416081c02c849306720eda04bc031019a0e0c58e809711422114073820716d604c45cc8573061904c643a911705c63bfc5a640e7806213645ce8097113223ac58e80cd070615842bb8b9f20221c140984097812e2e7c2bb80e4812f2e3c0728561012e081c5b580e7026315cc5cc40e791de15145ca84cb27cd025e0728573173a033407281f90ac22c745c7838317321c1480888f103c2025c5ca86c30441025e5ce8b8f163a00c412c805902f206a4813852905da36445a686db0116025a072c03109b1035e32a8270819b2c740188b0f0062321c0e382150ac209648ab904f28462e3c5cf86b11f662e645b58031019a14ac5ca84e1099a3d92066cb9f0e1a2e7480888eb107e21d4171830a813300c406b406f912a1f642848227043603ea036c0050b560c2444f4061a23241fa018c06105aa055402c8027013213fc04c806100de09640188083012a204c7ee829104264704244845c8063026403082dd00de054c0aa825903e20eb4106803100da3f740d682910156470418b859b081e19fc9cc403182a6055412c809903e2083403082dd006201b604a806c806301841d6820901324a9c066806f02a609647ee88d10522445405591c10062169c22e85410f8502660d0806f05220264072806104b20f843b48199254e033416e80590dfe47040738a5f1fb2218c4bc931f181e196409892fa81cf026403086ff03324a9c16e82590b5a3e0c3a7897881cb096403083e10ed24a9c16e907f18ae425c37f8b691ece48847c189788133066403083ad01ca0264057c4d5067502660728059004e054c0aa825910d227740308199075a218c0f88205019a01bc034897f015e026416e8059004e0f7478f81590f4e1734224852e8133055412c886900b2009c0f8806912fe02bc04c80e502a627740308199075a218c10282090706068495380cd05ba3e0c1808bbd0f4e09cc8918bdb00b20b74297842b01ce3a44224864909d239ec7678ed51dbe3b1c57882971a59039e29780e7089213a2073cbd715e61ab456a40e580c20164013815302aa096443489dd03420b7426492ef02aa09644348061075a07c410481a1254e01bc02c802705220f7432c80690efe364c4bf8fbd1ffe02bc78940cd80c20b740a9815504b20164013939f019a14b4073406d9302161a030c06100de039403640e78dba21a2036c05900de01840e0806d040e30041db914280db0184037805900da039c5a281c19efe0b3c23140e780c201bc072c6fb00de06840cc81db052101b658e878b0e4601bc036913500c2033603786fa80db018410390e3163a01bc03686fa81571964601828680db09d41038b1500b228040cc81db15ae034c5fa884911d20a5415c406182a6055412c8059004e018405580e500da07cc13a827f0332039c0e09051019a0d7c1ce8b2714022c7456b926b25de2cec36187b3068e0a0c1ad89b112fe2da44ee80af165e3c0c38087050e0e2cfc58a8d9d05ea49c2066c0610382033407280ab04b2016420a92ef08322e7c5eb8a2d05e222cc5ef441984b202ac02c806101ca03340e0841525de1ab420c834d1d49106605580e504fe0e7403081c120a201b40cc80e7019a07cc13a815302aa01640138ae3172a1b0c20c828306b626c44bf8b6913ba02bc5c5865b086e23ac3988b991906448493884e30b5a167c56e443795c60f142a7857f0e0a2dac5cc8d9d1faa374a20cc6c3068e2d3491f86e8882b2eec5c288d7143107060728bb900da09fc0cc80e700b2070213fc06d015601bc0aa825900b2009c0d688d104fe117427f847909823fc44ce40cd86be033407280ab073a49ac752439d84b201645d58b3517aa2e3c51092ef13e10d7e0308b9f06be0394055806104b201645a28bbb17ae28b49778b6686bf01845f540cd80c20334178cb45173e0d345f540cd80b2009c0a98155068e07cc141835b13ba09f413a80e50156018412c90bb019a2d0c5938b2f163a2b5c82892ef0cb6416c1df8b3b11d2208c36188490ae21c9c5fa40cd85e2016485d8061015603940f98275068e3f7413e828316d2009c4bf809902a605541ad89dd015e) (ReplayFast.packedGroup 6 0xc24773409195161d7c1a7809082f7135c15240c5818a2e3a09fcd9f0d724c2a09dc2db0a8504e6951813f02862a3a07ac0311ada3f3a078c031128d03466cf919f1cd502ee32b878d0cf5024e2a08f9302520bba03ac01f11fe3d62003cb35000e2ddc05d8bcd012601d40268bd307922e3c5108257070a41b4424883f222e28cc5ad40bb80ea1e4c049804d000e2ddc51083c9171e095c5e981f1070641b45198613166a21345ad8f0f106a0cfc9548bca80eb0f245c78a21000e2ddc5eb891d109220fc42887d91c72024c12b8b3500ea096401880bb01a22d6c172911703622f342b9820e81a33bfc0bb82e305d645a403891768177024c59a800716ee0f245108b8f016e02ec6008b5a817700c448e8849107e21443ec825705ca45f41118bcb01ea14ac03893a480eb29d459a83c9171e001c71c8bd714422f4c03a80ba81272af45e983c9000e2ddc1c490b7166a2e3c8378849107e21443fc884d106a06dc510825703c604f453a809317ae03445ad833f2552103c5e540d1a0de2cd442887f9036e095c0f1813d180229d2049c1b720660b941718eff16b501d631f89230a99001e1e482e1166a0f245c7839901a22f4c1e48b8f0f22288403a8187166a0d2c1ec885110fa212412b83bf135626bc36f80f102d6001c2388bbf0caa248c8bd80d512862fbc251840b0b760274019857d160222e440d87a1037611a2003c0d1000e03ac336914b053a184c13e817b012503c603a8007179603c4293931281a30f245c78075166a0d2c00380d1073212dc078cbd307922e3c3c88a21030e0f64428887d0dbe11c45df892312862fbc2dd83d681a301d45ad8bd307922e3c3c88187166a0d2c1ec884b103221443fc884d106a2124364910b22ce09d40688abd027a0e6c55e8a2104ae343c85b905681a30b8c5c78791077e43cc5eb822101e22f340688d9c81e31c142a78655177e3f1c068c2930c7e0aca03acbd30792288453a8207157a2e3c3c8907d14ea001c51083c917a601d41118b8f04ae081c55e8b35073641b442887f90a5a01c4078835f03c501d65c78bd314ea081c55e87911a1d001e510800715e2034c5e983c9171e1e446878abd166a081c05d8a74800f2eac5e98a2107922e3c3c88257135626bc15b8b35073241b44268851112620d43fc80bb14ea081c9ab8abd216e2d6c83e8d0f067e01c400380750446089c06781e3026e04ec0d587a50a560a645e59167060e09e205dca2104ae0e64836884f1192212c46988510fb221343f48bab0f2226ac4d7834b00f6326c0688b57044e033c85b80bb0316013409c8bd700223efc7e88bf10b7a1aa42f9865310090f2625284bd14ea0f2451084d502b629d43cd8bd3157a2cd409e8dfd06822d6c16a8af10cae034c26d88df1ff209d4417823307c20a545bb83af220a2f5a26dcb3502b62af453a813d1bfa0d045ad88210fd2136c309893a89b72f2c0b593ab1755135625e84a502b6288453a83c917a62af459a813d1bfa0d045ad83451f520b545d5827515e201ec85644d18da228cc37b86f9224e14c225ecbd30f360b5439a92a715e212f45bb44a5894a081c5bb84a5254e0b545e98af1097b0e545eb44a5957a129416a8af117ae37bc25e8bd2899b23fc1e644bd944238945bb44b38e3a1be43c1870b1e0912965e982d515e2195c4428a208753056c1d443458c2624c2175c031204d036e02c8a751bf22e3c34785ef04aa036c5d6865701460d2c59240db8d1e2f4c5c782551bf201642f789650cae233446180a310fa23a41a58345165a036c25184a520ca433c82d840522b2203417591b70a7636ac7148bca890f127c770437986f24bc2240c03106b9086e286821a88cf148c73b44638ba63f1221dc62f0e9d10de0318e3088470bbc6fc43a9875219ba1e4c24d1c9107be2e4843b23e9013619c84130f26009c2bb84d1194e3e2c02686d3079216b42cf81ef1f1d0f260138ca706720f243854421806209641e68bf3011626ca19cc5770671107e3c98b612839104e347868d0aee205a207c793129d0c1e36385d90a15086634786d10b05057e47f859502be04a410c414b869e3a72005c03d0fca051c005814b09f63d8c09b83f3060e104c7488fb109f6138c280850d260a3bc4767842d081d10660d1893d090d104e20982890fca052c01e8f6309e23b5c0ff8e88882b041c3d74413860e00f43f2814700161f2420984150102355a20ac3f3197d104e183803d0fca051c005814b1ec61f2427884fb007a04dc74884131ca61edc6cd4413807a0fcc27185010a1a05040408da91b2a16fc207c5d10826205442b93ec860f00f43f281470016052c27884fb1ec61f241478ee707e63a4476f8d5f0d4a0c1c8578080880f00c40d543ed88fe12d21cec059098631aa178c2f112490e462b480bd24cd047619f811c86bf04dc0d5435ba186230a188c6cb0d4d017602e9382861b009c0cd81a30116021443189a7193230ba0ecd38303420762183c50d26ee464a178c2fb08ce40ea0d3c031034d0b3e7358bd11b3d0a5e7c8911f2096454a13fc79b1e1d09ce16491c084433ed459a421380b2291a08fc3511d39013603380590e7a013406e811f03f314c474e411f8f26047a033c7930e7a178c02681f90762019c08fcf0f07da107c631822a80cf109c00e811f2006019c36941f98e7a)) (q (ReplayFast.packedGroup 6 0x9c09d81391f9640d42ae877a822314ac2448059004e262c021918908a604d42cf8110824b0b9443f8489091604946ba81430b1633249a84143824a016429684c9027211e429581a500fa0164264817524b212d442a85a7011904ee02c852d099204e481a852b0b3617242008da724b224cc5d2413988f214ac8c4845324b2166c25a885b10a9049602c84891e2e08f423c852b09c6156424690150072122c1218027030e1b7c0d29189001a16e46b8849f114e3bb476c8f751c1104465c48d8a821f05940b387b0820706dc11740db90563afa06bc013024900ae1cc91fe803312ec261802b05b6006402c84390f26035c2988c6b030a35440eb87150c02150c086825b0aee040c06d8a4d1e5904360ad8dfd01c304e472140d78056016416d84390f263a744448542818b14dc74e402b85b600ac00c810f00b20b7c06280d701c2150c5d18b9b1326130c25d8caf0c7e2e1416b81ed190210b410740e185b62e7a06bc0c501c20d2c5a280e104aa03141d080d709760432070c059018a0b6c2a184bb0986031465782db00560064087805915022e8c06b821314de24ac31f81ed085a320206bc05905be336a062c0c501ae038416d83bd00b22a9c53283a9173d038625d82db01ae0e8c02c92bf05be03845638acb021b18fc1ec40e185b6016406b92bf074603842b084bb077a0314086805905be0dc453e410d80b21e441ec863f150204f41ea40d781ae038600c802b021a0e6c24d40d781c2044408180c505b615842b980d712fa141480d8dff00b204ec5eb8143150104ee16d805906ee1ac40a1853f14c9035e2b084bb01c2031402c82df02c604ec14e83770d620ac453e80d714e10dde16d82df1bf22f4c5c7863f21d90ac60a18dfc853b0b6c02c82df173e2f5c5f48a81028600a209dc10d0056082435b40e1818a0b6c1cc83a7173d031626182df018a221c25d82db00560064087810d04d6040c08880e118ea0484158813b047625f46b4413b8222040c25d84c30032043c28a8cbe81c31adc1db836f1eaa489a062c2db00b2243c16f84bb127e2c72060c29d0fdd00de01b83f8805b171c30386f115a100ae088810f05ae114416d80c500562e24060810305be3e0c25d84c300b21bec298840d1cf2260c8718e330c7200641488e2b12c600b44cd40c58056043c96e86470c9a12ec228802b0222040c08680c1098601646fb8531081a04ec135402b88a20b6c26180590c62171c070848f0976191c1bb8607123224d40158ed107060e7406240e1891e130c31881110206114416d80c100320164070815b257e0dec06286f3149a253425d80da818b17bc00c82df08460bbc0628bd281c30b7c23e8111020611c483c80e1099e3e0c27240e1898618c423e848101c21144238822b05b62a1406d4481821a114416d8059137a12ec8e8894888e3171c16f913e88a30b6c2618059087314e4786442d8c621e121ecc2d707b1084e02c82df14fa2a045328a6105ae4c84521400b80163bda05ac9810169006600c8049020611420c2c63124b1006600c8489091a122c25d84c3021e016416f82130706061498688db136e16ac16d872b150203745328a3914de29f45388a5d0bde17dc40b8a7e84270064244848d0916043c02c82df0d6e452410a858b1b421cdc16d83a317f9061616b82130912123424584c305b6377402c818526a214e2206ccaf03063e940c9421384263a721ebc6070df5084e00c848909160f5c16d82130f064d4402c8ccd0c7e3cca205c29326150f5e20683d709861af424584890da24a3c6b882db091a102a206c6fb07ad102e0c28e6a87af0b6c261848d09160b7c1eb85c927864f5c26b832520323ff411982431f724c2c1b48e6a87af130c02c84bb195e043c9618d6a8033122c25d84c3021e01641eb8019081a102c16d8213195e2c8c6b5440d80321bec205c3d7091211e425d84c300b214c409d8caf230219f4714413b80b204ea1ecc9551149083e5cf8ae3072a2daa00cc2db091601641ec801911da3b9200cc3d905ae0f5c244848d0916130c087805926921af4298801918ba08843c189bd0986016429886bd091211e42d0820f0aae16640e38a4e841f016495f8111020617bc16f820f139a2e3a1ecc3d700b2449c2a143d789163a8a0c2c9bd0779007600e802503090f264b68e62873747a41354389806203721c2c2db07910d7e1638286867b081479143258b9217848f6430789024842172c04909010ad62ee85db194a4c7a151c2ff138a1e647c1429b9de23b1c2168ece84f33a342168e8284c717a4652421b864a3a8a0cec4390435065e0428197033a01040d0805905120b842648059004e03ac5518fc684431e4c25941c1a31a488a0ddc6910f3d015e16a8263273e184c347860d04f24524172841f0c0e1e6c1f08231279224642f781bb0b5a015c0e082a30f0a194415a41c1923225e423f8491053622b419e41bb8382098c309868f0992183413c82e50f360f8411a89191382265c23784b5044222c44bc8491037508863cd89170566407c00f822085cb184c3cd83e1046a098c13c81c112321d146f88f830b5e1b3c159901f003e088426442b39d8a0f2213cd39f2792056a110c71d0df2015c739846f0969083e3bd8cf68383122430381c100fa081e246848b1cd507c631a8666837710341e4418b9d12) (q (ReplayFast.packedGroup 6 0x8a613483cf0d1a08a4992877d0eae0e644164229837209a41e7822884733c6c1e88257143508a61098e9283731a3c3cc86f70d9a1bec6a881b9045205fc0188259047108a616e82df045206e410f426985ba2e120dcc41315660b7c1348a1901a60b741368bb505ce06e405e8f210aca2eaa173c4130ef909b6346879907dd09a616c8ae884cf1e6c2958266842b15a4933419d8d1a43620c4cd230a7104661ee8d50820f36ac53a8b4b06822c6a05fc623137100460188322801f041c052912e80173abc005848d1b75002e0058eb3018e353424584790892122475a8eab1d6216ec30c80112436167c75b858b0e562eec2188ea9232a3ab462f84eb0d2a21cc00788c10bea1aca008c48b1d6a11e47558619013a0f9c2448eb10892031c6a68033016e37fc10a8f790232062475687cb0fba046c62f84ed017e052443b807b00e624e4008400b80f202dc0638d4d033a1254005419d88f23adc75a85c100f237fc2e4844f018e353401980b71d5604641f3809d0c323ab40ce91ed064a07bc2e78e5b1cbe09a43e6419d9d6e1b7c28e8e9282333ad47558dbb02322dd40ce849d1d66113c00c935a82330b9c6dd8eab013a00cc43788710d8209b408c8e7f09c614042868ea9233a3acc14581fe85cf014c02a8e5b12ee3aa2136ceab07ce1ea4134826d1cb639fc4bb84e31d5214048ce828b1d65067630c809d07ce16ec0198b7508d2127429d819d13da3aa473f80550ba209b408c87b114da200c28091628313186404e83e70066206c62f8b7508d23ab424e853b033a27b47548e7f00aa09b4966400b9ef2122c7538dff1d26062475b914900150ac633e8d7d1d9a442214ec09d023643dc62f41f3991a07ca004c045001109e6013845b04f1096e34682df056105fe0bf8095007105fe260817e845b066c839413188ae3a7201cc131053a08b4347817f0d1a0b7c16b83611c8a1bec5c484b90d96066c0d181a10072010c244840308f24d446c5859d24a2096c0b089b701ca307a12dc93d05ce411c17482a6807305fc34786fb03420b5c1168289061a00e412d430d82fe1a3c37d81a3033612e414e82df05b20b9e49e8ad919610ac619c8c7c82630b74158834702610b960cd81a3147e0da43ac819285b7098470c42b1851205fc83f876911ba0a74158868d051205fc1168bb126150ac61b487ab05570da430b429d845a05fc34682d912f20b7c25c830d1cd508b6246829d05121a3c0bf82df004e1a34116907f08fe17346f4422d85ba04c41168346853b00fc16f8549015212e41554131853a00fc16f813110ce05fc04282d90972298c158413182fe0a7416f81050d1a04c43da429d853a0b6425c817f05be0c3474e42d782fe4fec25c91fd0a564802158cc2f1d390aae0bf803105be009c40782d906190a76346930c82ff0a7416f828905ba1a3c8ba868d05561eec1588213148e3ea40bf8537261650142d291b9198905fe16f82dd05b20a7415582b1148e1eec14491750d1a46cc29c817f0fda4c2a156c9db1c0d0aae16f829d22ea3e4414482ad05550ac614e8a08855b0b743468ba3018a3ea415682ff0b5a5012155c29d05ba2e8c16f82d922ea1a343da871f05590a7614e868f0df50a76298868f0f323c3a12dc68d04b639ba13cc0411051096e3468671276e26e434c83c8820b20f4018845b020a44ba12ac2c1237d05b6383816c847b407c0e7421384260b645708aeb069a2b4a109c23d203a296c6b58177042619c44cf80d3170a095c687825500e202140458fe50fae213c5a88383156600c4637852f101d095611e901d01a635ac52d8177170a343c1758ab5069a2a3211ec2df141d084e6b58a5b05be084c36d86910d0a075c25c8caf1c521c4c10f822884273ea40c1803118ed083e83b84270bce41fa0f6c95f15e907ae01889e2836f362495a84331ee50616018855482cf111c0eb8513086d059606e8e9c829f393488e4143948e282209dc963207d04e62998e9c826b2a445014129a27e38ca04fc0190252027c74684551d1104a604f8e8d0d1204942d78e88824b3a440928723004e027c746848b1d0217142478e8b09ea191c2498db709ba215c42e831b118204a436f8e8908aa10946d2820d0bc239fc7418e57055647e473382b722e504a62e386b30b1a1a4c7e982b50b6d049604f86891d1904461c484d901b9027e09284930b7e027c2478e8b0c9a191c3918e7d1b6e04443a0873d1d221b9427a8a5109ba37ec42e8859071223043dc86b30d261a547438129026a255c2db41358bde178c125827906ae395a088cdb71cfe0aac088409f9d22122c247809f1d0213d4745409f813e1a347c18e910b7a122c247847d092603bc7408e8b1d0a36dc733907b0c4a215c40d8c5f236e3dc4743409f8d1a3e0c74885bd1cfa1b942f78dfb038e48245c481350916123c23e84931d023a2c7428db714a2053c0ee872f1d0e027c73f811303d6139209ac4fb09f23a0424a8e8a824b122c740411181de399a073c059033e04d202cc05927aa0444024805901ce1652088c0590a5a02548034059824a3bfc02c84c908f2044409a939900f206842cd8139047a03ac465413980f206842959259239212d209ac04905ce1bea088c87f00b211e42648125022204e42958135034a05d465941358912016423c84c9024a044425a87730a56) (ReplayFast.packedGroup 6 0xa2407f83bb01d2440417f836d1f52407c0929171090d03fe08c808d0512477c0748681019503a614780a50df6023408c8297038e026637a8b42811b0294046803104b206a4168848f01310236046848f023202d41dd81a320e2127a046c48f02321a3405280b51f060a3c1de86fb07b619045a1940f011a44040d4819305da01044c0810a816b1a3416b80b502321cf43a086470c9a006433680630aa902d60a6868d0232076c24782e12876022c04287290e82029439e80e9070602d422d8f7708fa142c11080ff02be3e4c662858c84430534346808b016a1ca440840b5891e0464326868d05c23fac0a6808b010a076c0528f17047e1324249847d0169053608c868d029a0a5c052848f04423ddc1778bd315e229d41cd8bd50bfe2eaa0d1c68d05ad053614482d5019504d6346823501d640841704119814a124c53b40a5814a0a2414781350232032a09ac28f026a2e24370868d029a09fc3cd843707c208d42de414d8512032a09ac0a50a71032e34682d701de1d92052c1a30336032c144868d263e029416a862523724574289852b1f8e1e7c51b40a58d1a0b840658f83011606840428289014a45240e3910103fe2ec417e8f2b075a0494272849f114e3a7a092c4852485029659380a5091e124c07240a58d1a032c98f808b03420a3c38b80a5024a46e48dd852b16862cd46828d410bee04d2092c08b014a1a340cd81a308760b840d080cb051e1c5c16b848f024a0eec3438e7704d61b9414d412581160684042828f0e2e41c42bd8c2f09c6044c0928cfb129a3104541856306c2474c95b4125851e1c5c34682e1079e066c0d1843b0342061c092814d070a2d0a0a6c28f0e2e1a34337826a824b198c7d1868d07f621846658d6305361ef409a814d06b217dc70540cb85120a3c38b868d0e461934247864705ae124c07787651f8e1e5c9538655010a06840d184d90812198ca1d873d1f82153406581c71686160c135866f0cf6199c0928697053519ee62088e50dca3bb2337cd1b026a17dc76146679f460fec42e86bb0535195614781888ca736b46eb46419e964a647e1463593960b5490b456581621592318c68d003243ec2de42e987b20ba484383f8837b0ec45748bb5037a2dc2312c68d05ae006633680eb0031187e25b83d48017002c75346018c3e0b74300461f98020e7419f82dd06450ac69ee82b086c706ac073845c8577098404a88d0852b2114413829506c60aea30dc2570671107620e8592833b290c53d900914c1006600c819c801300640044279803209e220cc01913fd049600c8124826b006409a41ed803207b2159c0190565009e01384188c2300649c2405d80320172003c019000d021e01380868443009c1104603804e329a026c01900990a5e00c829682ab009c0aa41d9803207620edc01903b5019e00c80668c03006485c4159804e05622fec0270e1517d600c86028be7009c4ef42f9804e0be22f3c0191409178e00c925e8bc3009c3c245dd80321d8a2edc0190f29176600c87448b6300642d845d1803226122e7c0192355041600c81048b9300643dd45c5804e228a2e0c019110103b600c80ec8aa7009c2a945bf804e22c22dec01921b1116e00c845a8b6f006459b45a1804e35c22cdc0191429166600c8d108b1b00645d4401b804e006a2c3c0191fb5160e00c8b10846f009c11b42a9804e0aa2074c02701d115f600c8c188af7009c4d3457180323c2a2b2c0191be5011e00c80468abb009c308455b804e1c622acc0190f9d15560138d248a9b009c7c7454980322e1a2a2c0191c751506013857a8a7f009c683453b804e3e1229bc02716b1148e00c8f46849b0064126451f8032303a28ec02712dd14560138e1c8a17009c66b44ff804e3ff2276c0272261139e0138f8089cb009c2ad42cd80320b3203fc01900fd138e01389dc89bb009c7d544db80323cba26cc0272149135600c8a5281b3006406c44cf804e3df2264c0271c2d130e0138de0897b009c63d44bb804e25ea25ac027189112ce0138c6c894b006463843f180320fc2084c0190211128e00c890681ff009c07f4495804e2702240c027137d11de00c93ae88e3009c38d446980324dfa228c0271339113e00c8780889300644f244478032279a21cc01925a910b60138996884b00645fd4423804e11da123c027048d104e00c8548881b009c4ba42e180320b82132c01904c9100e00c89fc88030064500402f804e00ba1fcc01914190f9e01385b687b300644fb43d5803228721e0c01914550ec600c8a188753006450b43a3803228a21cec019140d0e6e00c8a2086f700644f543778032282a1b8c01914610d5e00c89ee869b00644fa4339803227ca192c019145d0c8e00c8a10861f0064509430d803228b2174c019144d009e00c802685cf0eb47ec873482070f0408142df94d22e341878b968197068c00c80272806059c7188cef0a1a3cfc7c240a58032029406542d780321322138c63f04db06e45db426985ae287a11cc4c104531a3c24681b900721d543478039097209c2109c68f258506e616c82df14322ba416f81b904d20f3c109822904da0e0c11c884b11a6212447488510fb221340f09075164e2ee425c8ba7219e4b9c1578b7112b60ec45dd426d85be06e413483cf203a09b450c8225156509b613483cf0452158434686910db1))))) (q (q (q (ReplayFast.packedGroup 6 0xc540ee8a8e80a302342478493004a07ac29c404b833e0f6c0fe8264807701fc01d868d05ae012c0288127004a1a3417084170ae2021c8ed8a5e810f0b243b6405180fe0f7401d804b024e1a3416b8025082e0b54314876c8097009434682d708ae10fc245847d091e01fc01d849301de3fb44a68051000e122c247847d1fda253452c8493004a1a34025811103d640547c18fa706a20f6c73c404b8916123c23e8fed129a124c02580ef0d1a021c4c5903508a2064c13081db02be2d72043c47d01de0094299851d004a14cc245847d091e03bc52c894d0a4a1da43bc86d700a208dc11f407f807601fc3468f83004a0b5c077851f08aa115c5c48291025e24ec0a6407f804a1a3416b864d0c8e11542a6851e8077068c012868d085601fc245845508ae10fc249848f08fa03bc043852d0a4e49645c485fd263e3e0c6c592510132158c01d809d0ae2150a04ec68d070a24ec4a691d1115102663468fd309d20e14719408780fe03bc249868d010e15c41a3826a810f01fc012868d0a3e124c22b848b0c9211547d1847d091e10fc21583cf04de0f6c98f8f83010e061c29481eb077619f426f849f0076503c16a84cd050e0c741a9883b10be0fdc760403b9e5a37647a18f3d1e3235cc7988f4500760fd404e8055051a215a043c49301de09ac01285330f4e1a3498f83db05aa02ac0e3834880ff009422b92f3004b021c03f84590516110424580251d3a3afc6ab809f1d923b9c4858e60810f01fc2e380250d1a0234145808723ce4a3410681f7066e16f412190072252031406b8348810f122c043879b122e0264346848f01260e1204cc68d0f061c742fe8f82810f03a403fc02501323f4c03f8087004a02d40128099010e01fc3468095038e023c0ed84b703d9035e0c58e9c81331bec04c40b5891612dc22e813b0521021e245808700fe009404682911cea06fc593408780fe1bec012868d1fa6071c04682e10522076c1ee8087016a02ac98f85e504c502d63d3818b018902ae14380d70cb1021e34690051106364c9ff80aa80ff01fc046807f09160a447cc82d504fa32fc14882750df600943468bb714b6021c7e981c7014a1ae413540a5a00a03c2043c6fb14b62d0c58c8403160a095c970884d106a457c5259005035600c452a8947191901fe043868d0916117424984b705aa022437d80251f320a4407f903f04e602947e9807f03e6204c2108378814b1a342a08128810f03bc23e86fb004a124c16a8095011e0a2427692ca804b021c012811905fe167c2d685a705f61a3405a80a50b6e1524259828b051205f409240b58d1a05947c140a5804a046417f808705161bec046817d028606ac0a880b5008a029205ac02502320bfc346808705161bec0be8143011a06ac018869f05f616dc2a480b5194a0fa20bec087004a046417f869f0b3e169c17d82170d1a05f429091c104e608ec6c282c1192a1d043cf4087804a046417f859f0b5a169c34680870e3a12ca043c087004a046417f82fb0d1a3e0c247894b2595069e04691e7052105463468f82810f009408c82ff0b5a169c043808d0522479c29f8f1c810f009408c82fb277202548b280870062401c0778025042e046417f868d1f06123c17d894b05c2167c2d38639192a0b4c1c1865106ba0ffc7c98b5d17a605445c74143948e0312092c48b1641047e4e185ce8233124c0529165024e4ee401292cb0d1a01fc1ed8d7505aa12dc2f140258d1a046408f814305aa069c0d48221024a005c01282f30ade268c3b4807f07b612dc2c342218d1a050c145832f1e6a02246f883dd00fd049604481190d1a047c0d383010352488c7b3814302b6069c08c811f0d1a06a41808221105e050c03f910106761da49118f670c9e18b4948913f1f5207fc8518e9d024a33dc11fc49f114e2cd2110c68d24464c7c11d8331192a0f746f841a98c9a191c1f382851eb608cc0959426834f046408f82d50d1a3e0c17b82f50f2e12dc78f4165891e252a0a1c0951105047e08c868d0ae20b8408f80952772401483f817705d6185404480af0daa057c65b8c94823f1a342b88fa905c2459403f815f02ca3e0c31a814f023e172c1ff929112e1047e0a182091f0e047a0afc3b5077a0bd438a864d0c8e130c3a0880907cd053634685708287024c08f41198926029207fc68d0ae20a42052c68d014a1bec1eb871d0b8e0a2c29f84b3038203fc4178f6d0486176a07fc68d014a14fc7c186fb0e3a0a8c10b8a5f002e03a49a482b281d30a2c06540b58c5e411c046868d05c23e649eb8a5f1cf206ac13240a581de023434680b5014a15c41488da50fc50296052868d254e3e0c0748f67244103a634692a71f0609742478cb8816b0294046868d016a4a9c16a931f1f06479c3a18290816b029434682e1016a171c1458da5251a0b4c7c68498816b0294046868d052216dc05a90db1f0645ac0d38142816b1a3488a82fd124a3e0c3a08b0e814b023434680a51f064f5c387869f091e0a4405a80e90b6e32940a1900503560dfc88a40e985aa252c8e740b5811a1a3405293d70522123c352857105aa0bd45b9808d0d1a122c7c981bf0b3502963f1808d0d1a44046d28291014a15641da8571077a16dc20c87150e82150462940a587b60f7416a9045050a0cbc480808907cd023634680a5023202d47c1808d23be) (ReplayFast.packedGroup 6 0x105c3a181c680eb10ac026813b0f2605b40b2852b002a03bc08e8d99102e122403a82690eaa1bdc92c842b03b211ec26385cd124a0da407f407582ca05b400a811d102e12242b087930dee1b2c6cc80f70856057c07781090a5601340038145029a0cfc6fe8075034239cc090414d8856042407b815f029a2d7a08ec0f7085605b40b2815f0d1e001c3c9801507de1bc42f780ef021204ec1c185a10e7e1944600906916be04745f0416582da10ac3c9816502da03dc215813b070604240af8c6b031217bc0be873f0ca241a453e417d802a16820b6c0250f261e0c3a384890df21b2c37d891707de137c34781cf000d03de07b8187085601343c987830e3a189c2a1810c81ef01ec215804d089e04ec1c1810901de03dc1a5930f1f3d05963478d5081ef057c0778109027a01ec00a813b070616842b080bd01ed057e077810914ca2e3c0a2852b172a0134016801502760e0c3c990911802158405e8b4d032a1fd43fb88930fae131484c90c51732101457182d90ba10426026802d01de005409d83830f262acc55381090a56300455e8ac3152e0cfc1e8884d112613141f78ac482130ce451c807b06960f4442687e901c20642077c0ef009a04245478793164e005402690910ac205545a082390d1e100405e80391e1e12241348d2e82ab100458e814d8f220892084c0ef009a04ec16e810882830b5c23c859281df03bc16e813b076604261e782d5151e10044968b411c4a2b5a077c52d0a4e04ec1c180ef1466038429185431676293c58e8ff320c20422077c52d0a4e1e4c07780dd002a28cc0a087470e2613045a08a4f163a2354426889302872cd45848b3f098a2cea0a0c5610aea226c59a413b8f26107c30188e6826b44cc83182af210504be8108ff90462439a094c2dd070904961008203093501860bb80608233350c191400b987a002a088c39702d9009e0cd8026820f013429740ff8d1a1972078c529057503be00a846a81d31a3479c40cb80622dea04fc09f1d1d03160318610816b1a343ab40ab802a0ecc3cb888a813b1f7c0e340998d1e176a046cca50b8902261788fc080ff0e4c1934067a0be352a028c42b0cda0b5a01dc6910e59007e2d89350802b0054043801f0d1a4a9c245848f004a059401d852b03be0e140708e0f26da35ea01dc015010e007c3cb92a708fa014404686470c9a137401d80250d1a14e4484840904c205e447f873d194a1f8458984ad085a4604490401f891611f400a80870c8e193426e848f007600943bb85930cda453420e850d048e007c2748b5c803f0054043803b0eee11f42c980250c9a107432384dd0cda091c286848f0d1a122c0288f2d17aa0e6c5d58bd31bce2e3a00ac015010d006637d849f0c822f5200ac03b096e0094298848f00ce1a3401d801501d60b844a58243046a0234012873d0c9a191c00c81a50a5e481c2a68155180244541884015807601fc346866d091e0b844a592a7011a009400c801f002a005c0e9848b0926072200fc03b00fe19a400f8427091e019c346866d05c2252c04683830032122c0448da50eaa06f41364089892611f401d807f0d1a19b4247806705c2252c0ed851b0c9a191c00c854d0516145481d877b0a75007e346803b00fe19b424782e1129619343bc8019003e315c17d84e10a7501fe046802500ce1cf43a0864d0d1a16148e485bc80cf00ec03f8067004901fe09a864d0c8e123c346854d246224442ef86050b79019e028852e805b0fc404c401980a2006414580cb091e00642e3868d00fe0ad423884751b4a022437886f30fde38d4026864707060a2c2f7808d05aa0ebc016806708da403c65081b1091614c41c28bb103fe132c04e80ab162a503c05a89e909ea3a52055c49309161a340558b4104d602d68578309013d02ae31c8677118e224c0558adb0fce2bda055c6390cee230c47488cf092602ac886839c81570a54135409d8d1a18e45db867716aa231c44987e715ce2dbc5588e250751022624780190b8e1a3403f82b508e2369429f8f830836494203fc0190b8e0a2c247868d16f201fc02b86070aba12cc2389231038218b487c85da80ff171c34684d70c9e176406540198032191c326854d0a5e009200cc48f0d1a3e0c00c862b0c5a494200cc68d263e006416a864f034601fc29780888033006434682e108fa26345d7803a8133186c2f340878032014625b803a80331a3401285af011a0a44247848b0d1a014401285af00764c7c03f801920ee09fc2b888b7058248d407580250a5609fc5c4868d1f06124c23e8557010e077c52f875101321ffc3454087929a041c135407f811a496434682e1127609fc14890770c61014603f803b01de014404380eb0cda0b548a59325077a296c74940878d1a2edc12f931f0c722ba40d38275218e0ec203fc08d09161a3401285af0eaa1a3498f807f20ee069a03fc68d1f0601fc0129195007612b4077805108fa123c24985af263e144c0438777034e47044b1812706aa02742338bd8813b0f7448d4087807612bc25680ef05a61a347c1807f004a4654028848b091e16bc0438b43166a334c79685f705aa452c232408785aa1a341de879f0ae245e203fc051011a122c247802500fe14e404392ed229209841de4087966a46a4297407f80a20234245868d091e124c01285af0282048469781b719c6)) (q (ReplayFast.packedGroup 6 0x29cc74e8117168603bc5a280070c7e0e844f084f91c35045e8af92531b62174c57740d581fa100406a840104a62c741df817d031a24bc42881a7229a2cec0b5822f0f2201440f6831d056e03f4131807300ee061c4ae8961002a29cc74e81170f4a0a6409c827701de3f8477c418d81fa2c740be87910802061c0c68d0f151e03745a2863f0742248c12f418d8802035606a825e81fb2c740be87910802094c0c38b271b0e01ec5a18075168a41f431f83a121be069c54789e1109a21442b087e90fb203f407c8227016e0f2c0c68543026e1b4465691e484c72c740be840104a6061c0888ba304c61f5c427906d070604ec4a28b4484c71004129890504bf12dc59741118262352a070c263151e09c458a870702222d0c3c48b0907860384421856b0cd61b241908b3b04ce0432070c40104c62a3c1388b150ac204445a1824f0ff222546bf825f01c2099c59d4271951e100433e856117e2033c45788cc822318fc1318b090d8a2a3c3c48271162a15fc4758111166909c654784010cfa158459a8739019e23d2131c2630ae619f458a826f872a09a616a8ad684c71c8c20081cb163a098c31f933a84c70e0c9d0838a84bf2c243f386c904bd040e127810284bf132c84d8b150f1215fc4618bf082872cec58486c9167e050c38288bc84b71b7c9358fc8848f192490589b91cde19849db423f9e0a41fa11cc44d08ae1bd437d845701b62f5211bc1c70c9643920d4c219285a06a211ac035028e197c8ea403787c6087401b863b1fe908ce1388bba845329e431f821c819f35e420040b9856e069a028c0b9019e420a016c02d00a1007e016801e812700b40494225805a0d8a0a0c02d0281039e01680e680b300b402c4197805a065a110c02d056508760168bd2800f00b400341db805a076a10cc02d0a79084e0168464841b00b44dd4203805a16c20fec02d0e5107de01685b683e700b42c341ed805a15c20f5c02d263507a6016855883bf00b42a441dd805a15120e4c02d27ad07060168920837b00b459841b9805a08720dbc02d13a106a601692de834f00b417041a3805a0b5a0cdc02d178906460168ac6831700b45f04189805a29f20bfc02d074505f60168b4082db00b45cd412d805a0c9208cc02d16fd043e0168af881ef00b454c40e9805a274a06fc02d139d02d60168be6812f00b45664069805a2fa202ac02d15fd00ee206833480731e74779403385be0c3a016c4c100aa1a3c34681b90072066c1098039097200b4166908e805b0a4c01c81b9005a025c25c82d90d0a1a44019868d007606c4118823b060a055c4318505211e09d412b8d7700d203ec3e887d30fae23a43f9884f057225145448afd073e254c0f440699aee02dc05e8da115122ae4218817c807700e40dc805505b200cc347868d01ee00ec3aa84891e0a1a34347803305b212e404b802d01ee01a406f8d77016a1cec90e8bea816b1a3c01982d9097200b402a81b9007201a416e82930eaa12246bb823900f610c41b280b503220ef206fc02d05b208e401d803903720b7403a86cd0da2423c1b28d4b0cb20954025807b0c960ef412d8a4e80d31a34347803305b203dc01d806901d2061c635406989721a4416c868d0d1e00cc04b802d037200e407b803b211e01a4119825705ba10c41148da11aee03f43e888e9021e0a4c6af86e501bd03a601c81b900aa1a3c09684b90d220b64346868f006600b402a81b9007203dc01d908f00d208cc16e80e9021e04641de929709121d5208cc2eb0a71043e03a86d1077a0bac2a140e989721a4416c803b0072423c03482330bd206e402a809700661a3c346875509120ac4074810f0d961b4412a874306f9043e08786e50edd043e53f82eb159e159c7b040f78fe2377476683750ede0d943728b8920a902d6538817d1485015602a84b90982182c8474055888600e2016c4b907aa0b641ec868f05ba025c05a802d20b609d42608054805b0ce41cf802d11d221248158b5107a20c343c783c10df603bc30080f6816b025c25c82d9021e02d41fc83d507b20e1c99992e708be207c89c884105d1043e0c4817f021e046442488e905b205b41ec418989720f5208cc30d012e1e2c86f83d308ee1804200410f812e0e84186409785ba0c8c0c584c1007206e416c82dd0d1e1a3406a8ae30232061c04b81a3031200b43e8810e8233148c08c8fe50fa223a443c90cf21420a4c2028755091a244a0d1c8e910f2433c8508293080a066e7ca875483230bac16881ea831712e416e8b8a8313299404b8aa682fb196c850908b057905b682d8275211d01a616680690666463a019c4c1097200cc338826d0d1e00e4847860b1b9204b62468754806700cc02ac039211d00ce30582890d1e3b8c05b816d0ce209b4347868d05b21a443428ecb1ab61d541f28055006611e42448ed31dd21864096803b049605f40c48edb18be206c45f86430e563bc20c4c6b50a1e362a0becee90b1e16e490d85531c160a7476d416d8d1e1a347774165a4260da41c483b6825b0e3c6ee8e6e80b7182c95682d2801b3a546a5800d00b63a72049cb5d14b6024c0df812d1f25024e9eb809282bf0ef44c7414d817a1fe403784f309d6079208ec0bd1be9043e05e80fa82132c0c087880c81ff0f9c17a84fe81ef056c09d83b505b2236410c868f0d9a1b3c36586fb0a62) (q (ReplayFast.packedGroup 6 0x2dc06480c3081a08042da830102263a5401e812903aa3ea405d85b907f621843f28149030e04e205dc0c30192268c3bc877104ba0064003809b038e185c2da8301099e0b542f1846f002a18da05bc21d05fa34fc81d815107ba151c7348ea3059618fc1f540a38cae42a45be8aac813b01bc04dc00701ea01d635c8075024e3f4a03ac0f50c3901ce33680eb07d9003e22b800e803301cc1d683af09b6001c00c879b00ea4a1c04d82f9014602741c08f6d1331028e0518006813701cc1d684db00ea4a1c003809b01470dac0e3409b80e601d41d683af000e006426d9287013a026c309828b1c3e01cc1d684db0032001c03a9287038e123410b80a19f6204a204dc79b12762e2492c89c5070101d600c879b00e6001c1d783ad04ce3004130805900ea14b4791800f0252033404e84db0136407c248894c813738543528fb080eb17cc17c8413122a414c0e6401980e600641d684db10c9006603a80190356262c1308073075a4f8c00380d90136071c73c82d50516105c0e0409b80ea00649f18073075a036400381c705220db416a83dd231d006603a8073000e0eb406c84db075e0254240800f038e0a3c45a81cb09221234177801880eb01cc03a85c901030a3c11c407580e6001c1d680d900ea02040e3836d06d612dc20b82d507b60f748c7832d0945020603983af002a3a7403bc007038e00e4494822901b63ebc24b84831fd901d60038539055a2822039c073038a1cd43b3837f0ed20b9c03a80a918ae0bcc0038009185608da03ac073038a1cd43b3837f05aa17ec2d682e714be01ba039c06f245e1b8c053837f0ece0f84130810080df45240034051874e001a027c211092224da01ac215043900ae1e781a6805302542034011806a323a003c007005201445278011168a00ac1c4801b068e00d6849804c803709641e681a7229a4cbc00d8095020d00ae0148b1d0802095c0be879100560e0c5a888510ff200445a2800700a2293c00a8a8f019e055483e8d0f0ac201c411181e3026e06ac077834703da08fa015c011168a001c0148051149e069c00a813b068e27648f04011800e00a40288a4f08022c7412b817d0f221c8c7e883a10c7e437c6ea89e110961d742b088d30e661b945a18c8f002212fa014c269005600a45a2817d0802195c06988f9072a44144618b15151e23a45d981c51ff21d9c873402b82fa00a45a2863f0f1210040158b15075a2a3c067824f219209a2015c17d005209bc5a2402984d210049538a8f049e033c1e7817d218a42a43e88b15125a008e4748715025d001e0be840100522b5c32b80d3000e2c743c882570269001e003802302fa005459a810d254e2d149358f52804700a456b8e9d02fa03bc3cd8b45021a2ecc1d683951629001e0be802915ae195c1e2807300463a7400a898b206a4f8c13087bf00564e7c077805907062d140038cfb0f1218fc0a180e10a963882015c0731a96008c13081a502c600a40be8ad70cae10049f18b09131640d43df8b3b0d920cac029818701a637f401a8b43005602043e280750baa3d8c0a383290236045441b80f300dd00ae8c188fa80530b54200817d163a24bc42887d9109a224c03980231d3a37f46a58051149e00a45a18de7164e14a459d8b350d861ecc279814d0a12141c0b78234805301445278b1d1d3a05f400a80ef168a323c31f83a11e4d008e0158a4f00a20b54200802b149e094c027813700522c740118345167601dc41087e91fe501de2008ad701a600ac527825302fa04dc0278029163a008c1a28b3b02d6026c07d80b700ed026e129818e8047100456b80d300e600ac527825302fa2d0c3c68023057e03ea03bcff9052609aa011c17d16861e342008ad701a6195c1e2802b149e094c09b809b04ea01dc41880bb1676231c46188cf1f5220d44748b091ff21b1492985810526008c2a782e30362028458a409b82fa2d0c3c68029163a100456b80d30cf205f4067863f254e2d1203bc5ef00e647c2014c40115ae034c0be865700e6352c0158a4f00ee094c09b895d12c21e4449791330146420c424809b11d2237c0148169021100ae0158031151e01d616a817d08022b5c32b80d31c4a441458a88011689013e20080731a962c9c03d8a4f009e2d0c0158e9d033209840be85f700620b5406580cf1bb609ac26b874e805710040188a8f049e04dc0be8b1d0f2224bc42887f90056033c82b8d0e809f039c0274073966a01cc06a8e9c80e73a740778075168a01cc59d40d580e200340988b2702fa2d0c50485f7034237f427b84fb0dd6238c4708847119210d499b840515ae0a3c1018f4e80eb04c400a86cf0a56293c9ef810d01fa4f243cd87ef0b924c32039c071001a04c428081f90a5e06846fe84f709f613c403987e728522c22039c17d0802224444b88d310a624bc58e939f07064252027c04f006205f42008b2700ea2c744978073109a224c37d852b03b223fc090820f080a37aa03ac0311d3a2a3c0be840101de2d1416a909f15ad01ce200817d0bde2c9c1e780751fa22d12027c613026214b48028073201a089458e879b04ce0984447804f164101ce098817d080224bc428887d00e614b4112840517de097a039c3cf149e0146200817d163a061c06a8543125e212c469884d106a1e440288b0902d2069c15b80fd04c601cc03b825312c2) (ReplayFast.packedGroup 6 0x17249ef91df07060074001800b060607748d885ad0d3e39b4153803304d606e4223881d13ad01ce8c2805f005e00740d391df01c6018c005833b0ef20b4c1b4805383ba068a01cc10500dd00be01780150072054c20a800f1b3d00e600e81a7005e4ecc0318073034500be0038015003a1adc017842114ae39ac0058c92805f00740d3801512f20b0c0178e6b03b200e47dd8b90807300544bc86b703b201147dd8a3b185e2d1a017c01d0046031c0d3801512f20b0c35b828f0006002c0488aa9067e2a6c7d485ed11ba3d5c51d8c2e80470e641d28aa8803b0b541e0801d016a2bec32b80d30b46007457d80b509aa2b241278e25218a2e043e883af0045007605a92a7003a02d49538031009e2bec5f583951701007657d8003078229fc03d825322362faa001cbb9000601341198015005e007401c8006803b013400e8031002a08cc75186070c1a002c9928f251d6a50b40db83b7242e090c04c80fe805f2ee4001801d00160a440d3804d046600540058007264a00bc10d8eb5242e011a017c0150016116c0828031105e0a5c79286b6803b1e6c39a800727920b5412e804d046600540178039040a014c03692a11d9a0a8400e886280a74f2400a8007009a08cc005879b0e6a00e4104820505aa097488a81270556240c39281f3063a3ea43688c5707923eb424e80be805f001c00a80310071000e001828f177200545c492590df600bc0d380530f2616840b38202805f000c5dc828f0df6003c0178053802a08cc025c00703b200e2017c79b05aa24ec37d9259002a04ec0778b17013e249403640039772005401780650bde183402582d50f36015c0ed805304662c5c003809f0006026c26d81c705f63004268409f83b6146c0d14003800e09b431f801500da4c342d581f312060c5400189a91ce24e6434a89c909de4122029c01500a62c5c0038039013641645498c010542021e88a806d80da4c32029c3830ac209b45dd8ae90f12195c33a88c511a6425400386b10251012e5dc8015009604ec1198ac11d69012e0d38065177218340058007077a180c04380530096071a029c26d0c7a2ee40059399013e50b4003806700a63a9473280a51d8d014e0038067014e3a5472c80530d36061c21440a7800e0c246a48e571d02029602984731e49027e0d3800b0095021e1da8007002a00e47518ef30612027c772836b02b608ac47f8a9301da314201cc0391d45019600582908097484c023cfc7034500be5dc80150b4208cc10f80151dd5004e3e380068017001c009800b002a00bc3e3401380160054017930b008e012c1ed83dd001600bc067801300ca021c18384e7208622a2043c065008e012c1ed8015005e033c009800700160104024930d09364164296852b180241dc454860701990196023804b07b6005401780cf0026001c005808700ca0104024930d01760a2c066843f18c5019600a8307177a1e9c0ac86d50a5e16741fe82a90b99004e009806510d1021e023804b07b6029404388a9002621a2052c04b001600542f280ba8097001c023800b002a00bc06781a703be07b41458289058e0a0498680a5009621a4024849b18e6033482c8855087e14ac52d40a585161bec0058015005e4c3414481ed03be011c0678a4723320294085821716ba01240e74047808e002e16081a7014e002c12a8c37018602dc02284d31cf21d0c1ef824a8187169c2d68d8e816f297c17388ff1526393c143400b814e01bc16080a7034e002c9e480b68017005401780a71cd6002c1608283034e14e429980c304ba056a061c6db030624f4431851112d212dc2cc400b85820a0c0178015014e1adc144828b034e10240bb8261127a218c1f08769000e1dbc7e98511062621ac2cc800b1d6a12dc11940a785820a240d38ddd02ae076c1ee8317049619641d683690f4e029c05b815b1106261c16684b70a5d02de600815a814f0b040d3831700ef0da406a4047802a00bc4bc40458616001a017c02f013900de0128d9e805f0a24145804703be07a401b82050402035409580c9018600ba01bc037008a129402381a705820c1c4a34037808e069c160828103da07dc144828b019e123400a83b50b9a3e8c06a836d0c6e01dc94086930d3e001c1de86450a9a1cfc4a6821d16ba2f547508e951d4617dc2f889ab006d01de31b85cd07cd011e16a80470b8212c404d80d505aa0f7402380a7065e0a2c0328ded0512262c00c854701b202dc9538133007a175c00a80770271036604d80d507ba136c3b640a78032473a023c09b01aa0f6c1ee801905aa011c0c9832d0efe202a023c49103ea026c06a83db1aea006405381d305160f7402380cf01b21dcc481855681b3026c06a801910160a1419781d708e2124c2e640d5838e001a067c289000e11f44b5847f05164c3423c80cd094e391c98540cda76e39bc489841110c21f2432489b9048e0d3c60340bb813625e41ee930d000e02ec093806c81774c344bc80070eda01b205bc3dd000e1db40e3408780ca0d7a01ed2a7000e026c01e80b7010e00e205bc09b000e4a9c04e820b091a00640e38903129a079c10e403d813a0f7404e80c30192006412e92a7000e026c0e3820b091a240c4a680b7081a0804094803d058e0cbc2e0828906ce242489b8138807b001c04d81c700320974953809d04161234481894d1bfa)))) (q (q (ReplayFast.packedGroup 6 0x135c0e482d5051e003400a800b0586007c5208023038e019c03c8c51005e416421780271e0a00cc19b8a571d2d009e16a8013000e000c36f81c909ae0b0c00f80231482071c628807920b2009c0dd8c6b0181009e00a89d480470b14005809e803f001c36f80150d6e3bd47e9806f0ede0dcc3578c5106a1003616a800d00061b7c8688e9c801b068c00186df21a200342f78b85000609b4376892f07610036005800c8027002c0d1800d9f8e01940068013020a068416a80030dbe005435b838f1ad617dc10c40138586004c006804506e630bc0084013801a015c16180030dbe002c80982a70b3a16b400f8045002630bc8ef8c930605007e00a81052732017424d40138462003416180030dbe002c0228a3f1aea3ea40138534801b0b0c006822d002346f4001400d85aa001c90981d9038d000e00181a7004600340058013191e00441da801f0c0e18340d18fc70cda0a7c25a401f8026003400a80030046323c3018793081e069c0058291086e007a017d0811d29004e00181a7004600340098043051e00bc0238645000d011e0059241067a1c74403402f8006010c1478013001a183430381a7004600546ab89130de61bc416285850fde023406080b3005e0ee406a82091359010e021804701aa000c011800d242e01349094047800601ca021c02300160a5c1484013801601c41488003034e008c006800b002601341da815b00a5004e0038003034e008c00683b70ab6010c16292170025010e001811f034500be301863308e21c82009c00d0456035a001c01301360054021930b008e010c01780130136008c1ed800d0f36000c00a86f1051e482c3ed81a3094e183425684af093602342c287510aa2064a023c0030026026c0178043002a4edc006879b0dee31cc73793fb1fd1010e0178013013600343cd801500861bdc37d85cd0d961b3481c849b09560194021c02f0026026c011800d0f36005414780430de21fbc12480b101663144091849a8087008c006879b0f06146448b802f07b6000c16a81571b4e48aa017c01300460f6c006879b00b21af441c401380460f6c006879b00260aac06a4013805e123400a80128067070c0d1402f804600340058007038e00bc11d882f255d00be006802307b61e6c00381c70556002c0d18fc7005e1a94050402f80460f6c006879b005e001c0e382ab00060054005828f0c0e00cc73c8fb903263db400c9235241500ce24a8243105e085c17f82fd0442178c33285e0805f008c1ed800d0f36005492c8b890b9a035425e81a308de0aac31b4023804601bc0208023002a00bc4bc803300ae002c0068043008e15bc02d81d90089016e00a89791fce0a3c0058a3f00de17340d080c50956049c21185b3093609943cd831e80af02b42b24047804600bc210918500c6017c006800b002a00bc4bc802300664f240d382c5051e16cc1618421008601bc2e680b70956126c0f892811281010e021806f060e02da019c0151cd600be01c8023813a0054006802312f2019402b86f3034e02dc16285470b7d008e00a8e6b004600340178407016e1884037402f8276001c55583a7071a0e9400c8aa080470054035800d0006002c963898f00ae177c38e806f034e2a9400e8fc700b50076161802f0dc5003600a800b003a069c0198023001a00ec16189d9016e01bc83f8a3f18a20212006c01d034e002c023801d001a00cc042808b0016035414881c909ae069c162809f86d228d4153408b834e002c14884d700760b0c5208c50810b002c00e800d0522072401981ab034e008c04f90050346403c5ea902f039d008e006800b014a008c053829100f201ba011c0a501160214019801d034e008c26b83bd002a01bc791819f12f20b0c49e8193054e074498c80b79fa6001a011c023001a00740d382b70006005400580a71a9a360c75984330b763bec2e98c65063622e42fc863f17d5029e00e80850779029600e81a7001a000c04f80850046057c00e81a7001a00cc0d5809f0376401c00a800b0346129c3368fc704a2126c28b81cf17a9027e005829103de0502045c033001a0074001808b013e06ac0bc817502ee32cc0528093812633fa052c00b187d027e019800d011605e40ba817302ee00740018cb3091233fc0df8b5d039208f2045c033033200349754085806600340c240238066003400e8023030a3daa011c033001a021400e8022810b101c1758179020d01ae2468e6a8067282400e8ba28047008c003402f83f625640358502801b0074042802f001a00cc13283b527be477c1b7836908460352042c01d00e7069c01dc00b008d003600e81a70016011c00e8085034e0b0c00681a104f10036006802f003a002c06a836903460774a01896705ca3b145ea400d803a01c40d3800b07e600340a094030912065c06a821702c22d72019c01d034e00cc042803b00e603940d182030aee03ac2b981bb09763eb2039c08b034e068c33680eb07da0b44835403b805e00cc00e8031034e01cc0d14033805e00740d3800b00660104021803b00a7014c0d140738016014e03b8fc6807717249ef81a7002a00ec029930d05860a9c8098e9d0b4a48d4092405381ba0eda01dc00b00a500ce9ef828f003a01c4001800b230a018c019803b148e331c0064033a30a00bc2e4801d002a01cc0198369148e4c32019c063005e) (ReplayFast.packedGroup 6 0x8400d80bd0016177401483ff09220e0c177821d096e38445c7402b8042006c00a858b092239aa014c00b100e48ba002c021017a00540ea8797162e00a4002874900de026c4bc82d51d99001600a8b170102001c1ed87970136010400282ab222a016423040298052001c01082d5001a04f400e8383002a1e5c05e800b049e0a44304860f0a6e15846b081948053008400d80150f2e1d243888b17059d008e011802785aa0072011c0bd049e034c862807f0fa1008605e802103aa00cc00a8b170f2e000c36f8009004e0f6c0038023000a0aac044930b00b214e2011cb17233e124401140278b161d24766849112f1008e3cb87470e1e001c0139221005a0c02010c003037a002400e80d3017a093c86280230faa1f443ec888d00fe2334010933700d200a42af821d099613f4003402980d20eac05e81d503d63edc0c540238012007413682332191008606980a30231003600f800d100200ac204801505b6001c04a803d00364ee404d8086801b007c00e8189005228e4010800d00462982014c37b002a02ac2bb800719ce067200fc029003e29fc0c48a810c7e006c00a825b14e9007e00e80290312195c1bd80d30f36184c00d86fd0d7e2a043c4863f003e298439a90b3147100a601580390036025444180290076025c07b80491d3900ee04a82610072006c0d681632772026c09b800b002a10ac00e817f00d2037c07480b501a602f41d58653005e4c2c32493dd0936158422085c313f6373c0d981b50f8100e600a801d0072006401d804315960c345f580bd00364ee409b8653005e4c2c14993dd1ff2126c41285610ff21f640f240438076006400e8657003618fc021804f078210942d1404f8c7e006c00e8657002a2a1c2f78673261637d44618293017a23a4867861e8087195c00a833915922a1c2f7867306b64c2a01dc031009d00e600e8095008603c400a803900760fe400d863f277200a404d811d153d00ee1ca8039861a2f7c5b18b8301a605c4886801b104a00a40818aca8057184c600852d012a17ac112401d802a00ac571801d00722c5c57e403980a200e40158ae3003a0f6408780150c7e00646ef80bd1512004c7b4403995e200ac571801d07b2043c1c183ad075e2a2457e8007017a15a40a286b1032a1fec84a401d803a00e49538a43081200ec16d805300b3001c005817700c202bc016c4db0059014e01c8adf003a290c01d83d915f64a9c54480bd049e001c56d831915e100ee00586df00a500e600e80390026290c0188029116a000c36f883280730074521800b0072000c4868afa80732b7c01d8afd07b2043c544824f017a18fc01c88f6803b016400e8afc80b34a9c5448057008e2bea00ec01d00af1b7c001804d8036459200ec3d9021e18fc57d804d15120074578404d8026013457d405591e6232447881e10ec1014e4868002808f001c09e834f008d01360a5800680930d0c00340479d3a00446fe404580363a72021c01b110500f69f18011110500ee3c6878700a900e62b48af0805f112c24680150d7a0354037802f0012000c36f84d724c24c2a017c02f03de1af422981411212069a017c4890916168403e4017837a08345ce40118016005c008803111fe2a4c00d80cb0342001c00a80090006019436f8cb31f52135c0e482a514be01b200bc00b0072012400881a1000e00f400b8067005e10bc01d4017802207fc01e801b0342005c14881c91762297a00bc0390092005c00d8011019606840cf81990062005460082ff222a1d54351869f0de608ac0d189a50952047c24d909b100215e201ec039002e00440188a930036032c0d0819f000e00f400a8009000600cc03286df09ae07241529427136a16aa01ec1a10012000c03286df02f6009a01cc01b0072004400d800b0062067c2ca830701960684003829109ae411c00a806c807742bc91383091d05004600d801080731b7c001403788aa00ce00481a6805b00543e34027802a035404d806c80470ebc09d402186f638940c4401f8cae0f143c487070ada443200ec3ab0e721fec1c8400d948600340c48a7f0f1a0dec05e824d0482389486290c9150229843e88019075e23a47fc82931b69004e00d80030dbe004c003801f007a097400e801512f209142cb803100ba1dbc6d089b524da01ec21c401f875a007c1ee825d0c2e001c16a82a1038e00c44af401f85aa001c1d683dd007a097400a800b261a0f2403685ab03e60c5424e89a9006228f488a9221063a167c00f842b08ae188c14884451371007e0058003052e1b7c3418290803b006c009804d03fa14e200dc00b082d003625b8a708013002400982d500061b7c00680150016007400f930b1dc617dc74e801b03522374109401b82ca086410992170036484a00fc01d00260054985800900061b7c0e484d70046004c06b8006803b002400186df003a135c00f926900ee2f4200fc01d003e009c35c8008803f0b5414780090026005400581ab200e0b4c3b5877309221d1c2c8401d8012004c006800b00ca17d40168806801300240098039154900260048013001a32fc00982068013004c00a8e6b0006003400982d5051e00dc161806f0dbe02a4004801d08d215f40c08021091a024a009c013000e007c01380cb00e9009e00186df09ae072406a806f0046270c0d1401f8076001c00980030dbe)) (q (ReplayFast.packedGroup 5 0x1c005834f008900360c3800b801a0012000c005004200040058beb254e2b22005c04d002d00063918017003a000400f801b005100063918017003e0014013801d0312008400b80250312006c00a800b00020a44494802f01364c2c717849b04120062000c1890036002c003828f02620d042158e611dc616242e988b9063609ec8ac80011d92118c21e8ebe804b001400d800b000e025c0128f35052203dc1a08130803b18fc00b801b0045005e002801700061b7c0048007004200ac00e802d010601a49538801007e016474e834301ed00b600e8017000600a60148006803b001400b801d010600ac01080030dbe00240038e9d068600b49538801152e00fc02c402d800a2b2c5b1803111690076002802b0006002400e92a7177617fc540402b802e001c00186ad1dcd00a60a5818880470054772401d8042002400e8a38802f001400980090042007400b8023159620040c880050042004c001800915662a7c48f93368047001400980210322001400380030d5a1e1c1d380210026002431f8ab300aa008c3ad8752803f061c00f8004804b1b7c0144019800a010400c8e6a803b00840018ab30bfe064200bc37b004228e2002c015000e00140c380b9005a005c017828f0516101c0d781ab200e00cc3078613003a00d40bb8f5b015e00ec04c40178066001404a8064800b001c00b80370066184c74e802508920864772863f009e03740028090802f001c0168025009200cc00b800b052204c422482190086013c06e802b0121013e3fe8a6a809300b437d40438c7e0e9c75a401d8856044474a88ab1cb10026004801c80830adc068403f856e0b6a01dc29f003900e615b82a0802f019422b86fb00ca023c1448095026201c452384490072005c04880dd029e057201cc23900c900d64fc80211c462a52016c01b006500a63098002801b0b5400640238f1a195c97a40218046002c148802d00520014010801b017a093c017809b09220bbc10e8bd704822efa00fc2d5003d00b601480bd000a008400d8015049e075401682d5003a43143e888e926160a4c8678ff9033500b600d8015077a39aa011c023004200d4038802d0036005412782d5003a102c1e34023806a00b40388005003200fc01c8023170500e605e80f90fb22334005824f03aa446c5f8801d0ca2177201ac071017a03e43e987f3005a0014010806907560b5401a801e805b008400d8071012a04c48b28017834e0adc0028021003610ac05e800b002a093c00b8a4720fa3ea407c87d511262e7c586816d0482271c31f8f06805312dc01040058042006c05e8dc5002a00142488bce800b07540158005034e) (q (ReplayFast.packedGroup 3 0xd0401380230c7e003c9538009074a04f400280151d5e381c1d784a1007204fa007c0050006006c00083711eda0dda004c0050006006c00083571eda0d32001c00102fe00140018009254e007474e400980020c34001863f0045000e00280130022000c36f80090002005c186801d003e0dec1308409100200fc02c800f131640ec1ce83f90b52001a007c00500260054007930c803f001400980010006011c19c401d800a000c36f80090002001c1a7834306f61024400803f00b20e7200bc0150c7e3a8c002863f00060004003834f06860dec00b803d0739005e0028013002a012a005c34f0015000600080170033) (ReplayFast.packedGroup 1 0x4001801b000a015c09680071d39001600180190009001e001800b000d0016001801b1d3a000c00680050006006c000800706f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32131 : (runProg 6 (evenMask 217) (s32131,get4 s32131 0) p32131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z711,(R (R (R Z4822 u48 48) u90 90) u112 112),Z711,Z711⟩,⟨(R u102 Z1757 102),(R (R Z5964 u18 18) u82 82),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2673 u20 20),(R (R Z7043 u18 18) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z165 u20 20),Z3697,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z5053 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1956 102),(R (R Z6200 u18 18) u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u88 Z2889 88),(R (R Z7217 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1286 u90 90),(R Z5509 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,Z6615,Z2189,Z2189⟩,⟨Z3124,(R Z7357 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4470,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R (R Z5703 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6836,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7756,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z6043,Z1812,Z1812⟩,⟨(R u49 Z2717 49),(R Z7112 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),Z5137,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1990,(R (R Z6226 u18 18) u82 82),Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R (R (R Z7235 u18 18) u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1345,(R Z5540 u90 90),Z1345,Z1345⟩,⟨Z2238,Z6703,Z2238,Z2238⟩,⟨Z3175,(R (R Z7638 u44 44) u92 92),Z3175,Z3175⟩⟩,⟨⟨Z606,Z4580,Z606,Z606⟩,⟨(R u22 Z1515 22),Z5750,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2528 113),(R (R Z6877 u44 44) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7788 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z750 79),Z4953,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1850 104),Z6120,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2771 22),Z7142,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u102 Z277 102),Z3823,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1156 88),(R Z5177 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z6475 u44 44) u92 92),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z473,Z4184,Z473,Z473⟩,⟨Z1397,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1397,Z1397⟩,⟨Z2303,Z6744,Z2303,Z2303⟩,⟨Z3218,(R (R Z7659 u92 92) u122 122),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5824 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7841 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z790 79),(R (R Z4998 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1885,(R (R Z6171 u18 18) u82 82),Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R (R Z7183 u18 18) u44 44) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3862,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5454,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2131 u106 106),Z6563,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3073,(R (R (R Z7283 u18 18) u44 44) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z4407 u48 48) u90 90) u112 112),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1465,(R (R Z5648 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2348,Z6764,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7701,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨(R Z1655 u92 92),(R (R Z5863 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2624 113),(R Z6991 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z716,Z4836,Z716,Z716⟩,⟨Z1782,Z5999,Z1782,Z1782⟩,⟨(R u84 Z2683 84),(R (R Z7049 u18 18) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3706,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5098 u48 48) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6210 u18 18) u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u88 Z2898 88),(R (R (R Z7222 u18 18) u44 44) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3992,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1292,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z6659,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3137 63),(R Z7411 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,Z4506,Z579,Z579⟩,⟨Z1503,Z5716,Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6844,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7761 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z737 15),(R (R Z4898 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,Z6071,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z7118,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,Z5146,Z1075,Z1075⟩,⟨(R u104 Z2006 104),(R (R (R Z6231 u18 18) u82 82) u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2972,(R (R Z7239 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R Z5548 u90 90),Z1364,Z1364⟩,⟨Z2277,Z6716,Z2277,Z2277⟩,⟨Z3188,(R (R Z7642 u92 92) u122 122),Z3188,Z3188⟩⟩,⟨⟨(R Z614 u92 92),(R Z4652 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1519,(R Z5769 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z6882 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,Z7794,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z754 79),(R Z4968 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1855 104),Z6136,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2790,(R Z7162 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z291 102),Z3829,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1162 88),(R (R Z5188 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6498,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3037 63),(R (R (R Z7260 u18 18) u44 44) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,(R Z4344 u106 106),Z481,Z481⟩,⟨Z1404,Z5600,Z1404,Z1404⟩,⟨Z2321,(R (R Z6751 u18 18) u82 82),Z2321,Z2321⟩,⟨(R Z3225 u122 122),(R (R Z7677 u92 92) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4700,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5834 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R (R Z7848 u44 44) u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5010,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z6176 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R (R (R Z7190 u18 18) u82 82) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1241,(R (R Z5469 u48 48) u112 112),Z1241,Z1241⟩,⟨Z2141,Z6579,Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R (R Z7287 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4420 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R Z5656 u106 106),Z1478,Z1478⟩,⟨Z2367,(R Z6818 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R Z7725 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4740,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5870 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6998,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z720,(R (R Z4855 u48 48) u112 112),Z720,Z720⟩,⟨Z1788,(R Z6011 u44 44),Z1788,Z1788⟩,⟨(R u84 Z2691 84),Z7058,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u84 Z184 84),Z3718,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5112 u90 90),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z6215 u18 18) u44 44) u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z7226 u18 18) u82 82) u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4004,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1300,(R Z5522 u90 90),Z1300,Z1300⟩,⟨Z2219,(R Z6672 u122 122),Z2219,Z2219⟩,⟨(R u127 Z3152 127),Z7450,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4537 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,(R Z5736 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6852,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z7766,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u79 Z742 79),Z4903,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,Z6087,Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z7128,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1096 22),Z5151,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2013 104),(R Z6292 u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2984,(R (R Z7244 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1383,(R Z5563 u90 90),Z1383,Z1383⟩,⟨(R (R Z2290 u106 106) u112 112),Z6722,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3198,(R Z7648 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z618,(R (R (R Z4660 u48 48) u106 106) u112 112),Z618,Z618⟩,⟨Z1536,(R Z5773 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6900 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7807 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z761 15),(R Z4976 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1859,Z6148,Z1859,Z1859⟩,⟨Z2806,(R Z7169 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3842,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1171,(R Z5418 u90 90),Z1171,Z1171⟩,⟨Z2104,Z6539,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R (R Z7267 u18 18) u44 44) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z485,(R Z4372 u90 90),Z485,Z485⟩,⟨Z1413,Z5606,Z1413,Z1413⟩,⟨Z2331,(R (R Z6755 u18 18) u82 82),Z2331,Z2331⟩,⟨(R Z3229 u122 122),(R (R Z7684 u92 92) u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4710 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z5846 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6970 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3392⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5032 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),(R (R (R Z6188 u18 18) u82 82) u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2859,(R (R Z7196 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1261,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1261,Z1261⟩,⟨Z2145,Z6587,Z2145,Z2145⟩,⟨Z3105,(R (R (R Z7291 u18 18) u82 82) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z531 15),Z4430,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R (R Z5668 u48 48) u112 112),Z1482,Z1482⟩,⟨(R u102 Z2382 102),(R (R Z6824 u44 44) u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),(R Z7736 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,Z4757,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5886 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z7026 u122 122),Z2652,Z2652⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),(R (R Z4864 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,Z6032,Z1798,Z1798⟩,⟨(R u49 Z2706 49),Z7101,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨(R u22 Z1032 22),Z5124,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u102 Z1970 102),(R (R Z6220 u18 18) u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2930 49),(R (R (R Z7230 u18 18) u82 82) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5532 u90 90),Z1311,Z1311⟩,⟨Z2230,(R Z6684 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z7574 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z595,Z4550,Z595,Z595⟩,⟨(R u22 Z1511 22),(R (R Z5743 u48 48) u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7783,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),(R (R Z4917 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1846,(R (R Z6102 u18 18) u82 82),Z1846,Z1846⟩,⟨Z2753,Z7133,Z2753,Z2753⟩⟩,⟨⟨(R u22 Z250 22),Z3793,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1150 u24 24),(R (R Z5168 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6450 u92 92),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2989,(R (R Z7248 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨Z462,Z4149,Z462,Z462⟩,⟨(R Z1390 u92 92),(R (R Z5571 u90 90) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6737,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3202,(R Z7654 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),(R (R Z5784 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R (R (R Z6905 u18 18) u82 82) u92 92),Z2541,Z2541⟩,⟨Z3331,(R Z7835 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z785 79),Z4983,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1863 104),Z6163,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2820 63),(R (R (R Z7176 u18 18) u82 82) u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3858,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5428 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2121,(R Z6551 u44 44),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4400 u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1420 u20 20),Z5630,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2343,(R (R Z6760 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z7694,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z686,(R (R Z4716 u48 48) u112 112),Z686,Z686⟩,⟨(R Z1631 u24 24),(R Z5850 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6978 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3397⟩⟩,⟨⟨⟨Z154,Z3680,Z154,Z154⟩,⟨(R Z940 u20 20),(R Z5041 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6195 u18 18) u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7200 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3880,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1280,(R (R Z5503 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2155,Z6607,Z2155,Z2155⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7341 u92 92),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4456 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,(R Z5691 u106 106),Z1494,Z1494⟩,⟨(R (R Z2397 u106 106) u112 112),Z6829,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7740 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,(R Z4813 u90 90),Z707,Z707⟩,⟨Z1736,Z5955,Z1736,Z1736⟩,⟨(R Z2669 u20 20),(R (R Z7038 u18 18) u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z713,(R Z4823 u90 90),Z713,Z713⟩,⟨(R Z1762 u106 106),Z5986,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R (R Z7044 u18 18) u82 82),Z2678,Z2678⟩⟩,⟨⟨(R Z167 u20 20),Z3699,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z951 84),Z5054,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1957 102),(R (R Z6202 u18 18) u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u88 Z2892 88),(R (R Z7218 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3885,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,(R Z5510 u90 90),Z1287,Z1287⟩,⟨Z2203,Z6623,Z2203,Z2203⟩,⟨(R u63 Z3125 63),(R Z7361 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4498 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R (R Z5704 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6837,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7758 u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R Z4888 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z6051,Z1813,Z1813⟩,⟨(R u49 Z2718 49),(R Z7114 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z5138,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2001 u40 40),(R (R Z6227 u18 18) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z7236 u18 18) u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5541 u90 90),Z1355,Z1355⟩,⟨Z2240,(R Z6712 u122 122),Z2240,Z2240⟩,⟨Z3177,(R Z7639 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z609,(R Z4624 u106 106),Z609,Z609⟩,⟨Z1516,Z5752,Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6878,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7789 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),(R (R Z4962 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),(R Z6124 u92 92),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2774 u38 38),(R Z7158 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3826,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1158 88),(R (R Z5179 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z6476 u44 44) u92 92),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,(R Z4316 u90 90),Z475,Z475⟩,⟨Z1398,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1398,Z1398⟩,⟨Z2304,Z6745,Z2304,Z2304⟩,⟨Z3219,(R Z7663 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z646 79),Z4692,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5828 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R Z7843 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z792 79),Z5004,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z6172 u18 18) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z7186 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R (R Z5460 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z2133 u106 106),(R Z6568 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3082,(R (R (R Z7284 u18 18) u44 44) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z512,(R (R (R Z4408 u48 48) u90 90) u112 112),Z512,Z512⟩,⟨Z1468,(R (R Z5649 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2354,Z6780,Z2354,Z2354⟩,⟨(R u63 Z3244 63),Z7702,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,Z4733,Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5864 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6992,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z717,Z4837,Z717,Z717⟩,⟨Z1783,Z6000,Z1783,Z1783⟩,⟨Z2684,(R (R Z7050 u18 18) u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u84 Z181 84),Z3708,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6211 u18 18) u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u88 Z2900 88),(R (R Z7223 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z3996 u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1294,(R Z5518 u90 90),Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z6663,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3138 63),Z7413,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z586,Z4510,Z586,Z586⟩,⟨Z1504,(R (R Z5728 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6846,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R (R Z7762 u44 44) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z738 15),(R (R Z4899 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z7119,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1084 22),Z5147,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2007 104),(R (R (R Z6232 u18 18) u82 82) u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2977,(R (R Z7240 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4106 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R Z5550 u90 90),Z1366,Z1366⟩,⟨Z2278,(R Z6719 u92 92),Z2278,Z2278⟩,⟨Z3194,(R Z7643 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u22 Z1520 22),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2533 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,(R Z7795 u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3615,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z757 79),(R Z4969 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1856 104),Z6139,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 Z2793 102),(R Z7163 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1165 88),(R (R Z5189 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2083,Z6504,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z482,(R (R Z4354 u48 48) u112 112),Z482,Z482⟩,⟨Z1406,(R Z5601 u106 106),Z1406,Z1406⟩,⟨Z2326,(R (R (R Z6752 u18 18) u82 82) u92 92),Z2326,Z2326⟩,⟨(R Z3226 u122 122),(R (R Z7678 u44 44) u92 92),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4702,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z7850 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5011,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z6182 u18 18) u82 82),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R (R Z7191 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1242,Z5471,Z1242,Z1242⟩,⟨Z2142,Z6580,Z2142,Z2142⟩,⟨(R Z3095 u44 44),(R (R Z7288 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R (R Z5659 u48 48) u112 112),Z1479,Z1479⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6819 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3250 127),(R (R Z7726 u44 44) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,(R (R Z4747 u48 48) u112 112),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5871 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7000 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z721,Z4857,Z721,Z721⟩,⟨Z1789,Z6015,Z1789,Z1789⟩,⟨(R u84 Z2693 84),Z7062,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u84 Z186 84),Z3719,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R Z5114 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z6216 u18 18) u44 44) u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2912,(R (R (R Z7227 u18 18) u82 82) u92 92),Z2912,Z2912⟩⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,⟨Z1301,(R (R Z5525 u90 90) u106 106),Z1301,Z1301⟩,⟨Z2223,(R Z6675 u44 44),Z2223,Z2223⟩,⟨(R u127 Z3153 127),Z7458,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4538 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u22 Z1508 22),(R Z5737 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2515 49),Z6854,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7767 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),(R Z4907 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1834,Z6091,Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z7129,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R Z5153 u48 48) u112 112),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2022,Z6406,Z2022,Z2022⟩,⟨Z2986,(R (R Z7245 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R (R Z5567 u90 90) u106 106),Z1387,Z1387⟩,⟨(R (R Z2291 u106 106) u112 112),Z6727,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3199,(R Z7649 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z619 15),(R Z4664 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1542,(R (R Z5775 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2537 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7814 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),(R Z4977 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1860,(R Z6152 u44 44),Z1860,Z1860⟩,⟨(R u63 Z2808 63),(R Z7171 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5421 u90 90),Z1181,Z1181⟩,⟨Z2107,Z6540,Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z486,(R Z4376 u90 90),Z486,Z486⟩,⟨(R Z1415 u20 20),(R Z5610 u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2338,(R (R Z6756 u18 18) u82 82),Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R (R Z7687 u92 92) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,(R (R Z4711 u48 48) u112 112),Z669,Z669⟩,⟨(R Z1628 u24 24),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6971 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3393⟩⟩,⟨⟨⟨Z146,Z3666,Z146,Z146⟩,⟨(R u113 (R u65 Z857 65) 113),Z5034,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R (R Z6190 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2880 u40 40),(R (R (R Z7197 u18 18) u44 44) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z364,Z3877,Z364,Z364⟩,⟨Z1273,(R Z5492 u106 106),Z1273,Z1273⟩,⟨Z2146,Z6591,Z2146,Z2146⟩,⟨Z3114,(R (R (R Z7292 u18 18) u82 82) u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z539 79),Z4432,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1490,Z5671,Z1490,Z1490⟩,⟨(R u102 Z2383 102),(R Z6825 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),Z7737,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R (R Z4764 u48 48) u112 112),Z704,Z704⟩,⟨Z1712,Z5922,Z1712,Z1712⟩,⟨Z2653,(R Z7028 u44 44),Z2653,Z2653⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4866,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,(R (R Z6034 u18 18) u82 82),Z1800,Z1800⟩,⟨(R u49 Z2707 49),(R Z7106 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,Z5125,Z1049,Z1049⟩,⟨(R u102 Z1975 102),(R (R Z6222 u18 18) u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2932 49),(R (R (R Z7232 u18 18) u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4034 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1314 u18 18),(R (R Z5535 u90 90) u106 106),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2235,(R (R Z6688 u44 44) u122 122),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z7592 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z600,(R Z4562 u106 106),Z600,Z600⟩,⟨Z1512,(R (R Z5747 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2525 113),(R Z6873 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7784,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4919,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1847,(R (R Z6103 u18 18) u82 82),Z1847,Z1847⟩,⟨(R u22 Z2757 22),Z7134,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z259 22),Z3794,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1151 u24 24),(R Z5173 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6455 u92 92),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2990,(R (R Z7249 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨Z465,(R Z4164 u106 106),Z465,Z465⟩,⟨(R Z1392 u92 92),(R (R (R Z5573 u48 48) u90 90) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,⟨Z3203,(R (R Z7655 u44 44) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z631 15),Z4676,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5785 u48 48) u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3333,(R (R Z7836 u44 44) u122 122),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z786 79),(R (R Z4987 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1864,Z6164,Z1864,Z1864⟩,⟨(R u63 Z2826 63),(R (R Z7177 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5439 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2125,(R Z6552 u44 44),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4404 u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1447,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1447,Z1447⟩,⟨Z2344,(R (R Z6761 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z7695,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,(R (R Z4718 u48 48) u112 112),Z688,Z688⟩,⟨(R u88 Z1646 88),(R Z5852 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2621 113),(R Z6979 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3399⟩⟩,⟨⟨⟨Z159,Z3683,Z159,Z159⟩,⟨(R Z941 u20 20),(R (R Z5047 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6196 u18 18) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7201 u18 18) u82 82) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3881,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R (R Z5504 u48 48) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨(R (R Z3121 u92 92) u122 122),Z7343,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5692 u106 106),Z1495,Z1495⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7744,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R Z4815 u90 90),Z708,Z708⟩,⟨(R Z1737 u38 38),Z5960,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u20 20),(R (R Z7040 u18 18) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z714,Z4827,Z714,Z714⟩,⟨Z1765,Z5991,Z1765,Z1765⟩,⟨Z2681,(R (R Z7047 u18 18) u82 82),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z175 84),Z3701,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z952 84),Z5056,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1958 102),(R (R Z6203 u18 18) u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7219 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨Z1289,(R Z5511 u90 90),Z1289,Z1289⟩,⟨Z2204,(R Z6628 u122 122),Z2204,Z2204⟩,⟨(R u63 Z3127 63),(R Z7387 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z562,(R (R Z4500 u48 48) u112 112),Z562,Z562⟩,⟨Z1501,(R (R Z5713 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6842,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7759 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z734 15),(R (R Z4890 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,Z6059,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z7116 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R Z5141 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z6228 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7237 u18 18) u82 82) u92 92) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z5544 u90 90) u106 106),Z1356,Z1356⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,⟨Z3182,(R Z7640 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4634 u48 48) u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u22 Z1517 22),Z5763,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2530 113),(R Z6880 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7791,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),Z4964,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1852,Z6131,Z1852,Z1852⟩,⟨Z2781,Z7159,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z286 102),Z3827,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1159 88),(R (R Z5183 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6492 u92 92) u122 122),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,Z4320,Z478,Z478⟩,⟨Z1400,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1400,Z1400⟩,⟨Z2318,(R Z6747 u122 122),Z2318,Z2318⟩,⟨Z3223,(R Z7674 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4694 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5832 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R (R (R Z6912 u18 18) u44 44) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R (R Z7845 u44 44) u122 122),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z810 u112 112),(R (R Z5008 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1893 u38 38),(R (R Z6174 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R (R (R Z7187 u18 18) u82 82) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1236,(R Z5466 u106 106),Z1236,Z1236⟩,⟨(R Z2134 u106 106),Z6571,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3086,(R (R (R Z7285 u18 18) u44 44) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),(R Z4412 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,Z5650,Z1470,Z1470⟩,⟨Z2355,Z6783,Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R Z7722 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,(R Z4737 u90 90),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z718,(R (R Z4845 u48 48) u112 112),Z718,Z718⟩,⟨Z1786,Z6007,Z1786,Z1786⟩,⟨(R u84 Z2688 84),(R (R Z7051 u18 18) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z182,Z3710,Z182,Z182⟩,⟨(R u84 Z1006 84),(R Z5105 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6212 u18 18) u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7224 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4000,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1295,(R Z5519 u90 90),Z1295,Z1295⟩,⟨Z2217,Z6667,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7414,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4522,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u22 Z1505 22),Z5730,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2511 49),(R Z6847 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7763,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z739 15),(R (R Z4900 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1821,(R Z6083 u44 44),Z1821,Z1821⟩,⟨(R u113 Z2732 113),Z7125,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1085 22),Z5149,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2009 104),Z6264,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,(R (R Z7242 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4108 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5559 u90 90) u106 106),Z1381,Z1381⟩,⟨Z2288,Z6720,Z2288,Z2288⟩,⟨Z3195,(R Z7646 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1529,(R Z5771 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z6891,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z7796 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨(R u15 Z759 15),(R (R Z4972 u90 90) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1857 104),Z6140,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 Z2796 102),(R Z7165 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨Z1167,Z5190,Z1167,Z1167⟩,⟨Z2084,(R Z6530 u122 122),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z483,(R (R Z4356 u48 48) u112 112),Z483,Z483⟩,⟨Z1407,(R (R Z5604 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2327,(R (R Z6753 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3227,(R (R Z7679 u44 44) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),Z4706,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R (R Z6916 u18 18) u82 82) u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5014 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z6184 u18 18) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2852 127),(R (R Z7192 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3874,Z349,Z349⟩,⟨Z1259,(R (R Z5484 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2143,(R Z6583 u44 44),Z2143,Z2143⟩,⟨(R Z3096 u44 44),(R (R (R Z7289 u18 18) u82 82) u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4424,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,(R Z5665 u106 106),Z1480,Z1480⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6820 u92 92),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3251 127),(R Z7729 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4749,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z722,(R Z4861 u106 106),Z722,Z722⟩,⟨Z1791,Z6019,Z1791,Z1791⟩,⟨Z2694,(R Z7067 u122 122),Z2694,Z2694⟩⟩,⟨⟨(R u84 Z187 84),Z3722,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1025 22),Z5116,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u102 Z1967 102),(R (R Z6218 u18 18) u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z7228 u18 18) u82 82) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4024 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1304,Z1304⟩,⟨Z2224,(R Z6679 u44 44),Z2224,Z2224⟩,⟨(R u127 Z3154 127),(R Z7467 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4539 u48 48) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u22 Z1509 22),(R (R Z5739 u48 48) u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2518 49),(R Z6855 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z7768 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4910,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6095,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z7131,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5155,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2029,(R Z6432 u44 44),Z2029,Z2029⟩,⟨Z2987,(R (R Z7246 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,⟨(R Z1388 u92 92),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2292 u106 106),Z6728,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3200,(R Z7650 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),(R Z4668 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5779 u48 48) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z7817 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z764 15),(R Z4978 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1861 104),Z6155,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2814 63),(R (R Z7173 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5424 u90 90) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2108,Z6547,Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R (R (R Z7271 u18 18) u82 82) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z496,(R Z4384 u90 90),Z496,Z496⟩,⟨(R Z1418 u20 20),(R (R Z5613 u48 48) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2340,(R (R Z6758 u18 18) u82 82),Z2340,Z2340⟩,⟨(R u63 Z3233 63),Z7688,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R (R Z4712 u48 48) u112 112),Z671,Z671⟩,⟨Z1629,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2607 49),(R Z6972 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3394⟩⟩,⟨⟨⟨Z148,Z3668,Z148,Z148⟩,⟨Z917,(R (R (R Z5038 u48 48) u106 106) u112 112),Z917,Z917⟩,⟨(R u102 Z1906 102),(R (R Z6192 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),(R (R Z7198 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3878,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1274,(R Z5493 u106 106),Z1274,Z1274⟩,⟨Z2153,Z6595,Z2153,Z2153⟩,⟨(R Z3118 u122 122),Z7297,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4444 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,(R Z5688 u106 106),Z1491,Z1491⟩,⟨Z2384,(R Z6826 u92 92),Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z7738,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4766,Z705,Z705⟩,⟨(R Z1734 u38 38),Z5930,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2655,(R Z7029 u44 44),Z2655,Z2655⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),(R (R Z4879 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R (R Z6035 u18 18) u82 82),Z1808,Z1808⟩,⟨(R u49 Z2712 49),(R Z7107 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,Z5128,Z1063,Z1063⟩,⟨Z1977,(R (R Z6223 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7233 u18 18) u44 44) u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4036 u48 48) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1341,Z1341⟩,⟨Z2236,Z6691,Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R Z7622 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,(R (R Z4576 u48 48) u112 112),Z602,Z602⟩,⟨Z1513,(R (R Z5748 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2526 113),(R Z6875 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z7785,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3587,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4920,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1848,(R (R Z6104 u18 18) u82 82),Z1848,Z1848⟩,⟨(R u22 Z2766 22),(R Z7136 u122 122),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3808,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1153 u24 24),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2062 104),(R Z6456 u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2991,(R (R Z7251 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨Z471,(R (R Z4174 u48 48) u112 112),Z471,Z471⟩,⟨Z1393,(R Z5574 u90 90),Z1393,Z1393⟩,⟨Z2300,Z6739,Z2300,Z2300⟩,⟨Z3212,(R Z7656 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4678 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5788,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,Z7837,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z787 79),Z4988,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1868,(R Z6168 u122 122),Z1868,Z1868⟩,⟨(R u127 Z2834 127),(R (R Z7178 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5441,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2128,Z6555,Z2128,Z2128⟩,⟨Z3068,(R (R Z7281 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4405 u48 48) u90 90) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1452,(R Z5636 u106 106),Z1452,Z1452⟩,⟨Z2345,(R (R Z6762 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z7696 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R Z4720 u48 48) u112 112),Z689,Z689⟩,⟨(R u88 Z1647 88),(R (R Z5853 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2622 113),Z6989,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3412⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3686,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z5051 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6198 u18 18) u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7215 u18 18) u82 82) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3882,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),(R (R Z5505 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2159 u44 44),(R Z6611 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3122 u92 92),(R Z7348 u44 44),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R (R Z5698 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6834 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7754 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,(R Z4816 u90 90),Z709,Z709⟩,⟨(R u102 Z1750 102),(R (R Z5962 u18 18) u82 82),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2671 u20 20),(R (R (R Z7041 u18 18) u82 82) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z715,(R (R Z4834 u48 48) u112 112),Z715,Z715⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u84 Z2682 84),(R (R (R Z7048 u18 18) u44 44) u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z176,Z3703,Z176,Z176⟩,⟨Z969,Z5092,Z969,Z969⟩,⟨(R u102 Z1960 102),(R (R Z6204 u18 18) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 Z2897 104),(R (R Z7221 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z3959 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1291,(R (R Z5514 u90 90) u106 106),Z1291,Z1291⟩,⟨(R Z2210 u44 44),(R Z6656 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7390 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z565,Z4502,Z565,Z565⟩,⟨(R u22 Z1502 22),Z5715,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6843 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7760 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),(R (R Z4894 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,Z6063,Z1815,Z1815⟩,⟨Z2724,(R (R Z7117 u92 92) u122 122),Z2724,Z2724⟩⟩,⟨⟨(R u65 Z225 65),Z3746,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5144 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2004 104),(R (R (R Z6230 u18 18) u82 82) u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2961 u122 122),(R (R Z7238 u18 18) u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,(R (R (R Z5547 u48 48) u90 90) u112 112),Z1361,Z1361⟩,⟨Z2276,(R (R Z6714 u18 18) u82 82),Z2276,Z2276⟩,⟨Z3186,(R Z7641 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z613,(R (R Z4636 u48 48) u112 112),Z613,Z613⟩,⟨(R u22 Z1518 22),(R (R Z5764 u48 48) u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2531 113),Z6881,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7793 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z753 79),(R Z4966 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1853,Z6132,Z1853,Z1853⟩,⟨(R u102 Z2787 102),Z7160,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1161 88),(R (R Z5187 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2075 104),Z6496,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3035 63),(R (R (R Z7256 u18 18) u82 82) u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z480,Z4340,Z480,Z480⟩,⟨Z1401,Z5598,Z1401,Z1401⟩,⟨Z2319,(R (R Z6749 u18 18) u82 82),Z2319,Z2319⟩,⟨(R Z3224 u122 122),(R Z7676 u92 92),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4696 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5833 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z7846 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z811,Z5009,Z811,Z811⟩,⟨(R Z1894 u38 38),(R (R Z6175 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7189 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1239,Z5467,Z1239,Z1239⟩,⟨Z2135,Z6572,Z2135,Z2135⟩,⟨(R Z3092 u44 44),(R (R (R (R Z7286 u18 18) u44 44) u82 82) u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4418 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,Z5653,Z1471,Z1471⟩,⟨Z2358,Z6791,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z7724 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z4738,Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5869 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6996 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z719,Z4849,Z719,Z719⟩,⟨Z1787,Z6008,Z1787,Z1787⟩,⟨(R u84 Z2689 84),(R (R (R Z7052 u18 18) u82 82) u122 122),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3716,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z6214 u18 18) u44 44) u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7225 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4002,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1298,(R Z5521 u90 90),Z1298,Z1298⟩,⟨Z2218,Z6668,Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z7444,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4534,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1506,Z1506⟩,⟨(R u49 Z2513 49),(R Z6851 u44 44),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3271 63),(R Z7765 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),Z4901,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1822,(R Z6084 u44 44),Z1822,Z1822⟩,⟨(R u113 Z2733 113),(R Z7127 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1086 22),(R Z5150 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2010 104),Z6272,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2981,(R (R (R Z7243 u18 18) u44 44) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z449 65),(R Z4136 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u112 112),Z6721,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3196,(R (R Z7647 u44 44) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4659 u48 48) u106 106) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1530,(R Z5772 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2535 113),Z6895,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7804,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4975 u48 48) u90 90) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1858,Z6147,Z1858,Z1858⟩,⟨(R Z2801 u86 86),Z7167,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3832,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1168,Z5192,Z1168,Z1168⟩,⟨Z2096,Z6535,Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R (R (R Z7264 u18 18) u82 82) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z484,Z4368,Z484,Z484⟩,⟨Z1410,Z5605,Z1410,Z1410⟩,⟨Z2328,(R (R Z6754 u18 18) u82 82),Z2328,Z2328⟩,⟨(R Z3228 u122 122),(R Z7682 u92 92),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4709 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5845 u106 106),Z1606,Z1606⟩,⟨Z2594,Z6923,Z2594,Z2594⟩,Z3380⟩⟩,⟨⟨⟨Z139,Z3663,Z139,Z139⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5017 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R (R (R Z6186 u18 18) u82 82) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,(R (R Z7193 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1260,(R Z5489 u106 106),Z1260,Z1260⟩,⟨Z2144,(R Z6584 u44 44),Z2144,Z2144⟩,⟨(R Z3097 u44 44),(R (R Z7290 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4426,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1481,Z5666,Z1481,Z1481⟩,⟨(R Z2373 u38 38),(R Z6823 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3252 127),Z7730,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4755,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5882,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z7022 u44 44),Z2647,Z2647⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z723,Z4862,Z723,Z723⟩,⟨Z1796,Z6023,Z1796,Z1796⟩,⟨Z2700,Z7097,Z2700,Z2700⟩⟩,⟨⟨Z189,Z3724,Z189,Z189⟩,⟨(R u22 Z1027 22),(R (R Z5123 u48 48) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u102 Z1968 102),(R (R Z6219 u18 18) u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2921 49),(R (R (R Z7229 u18 18) u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4030,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,(R Z5531 u90 90),Z1307,Z1307⟩,⟨Z2229,(R Z6683 u44 44),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z593,(R (R Z4540 u48 48) u112 112),Z593,Z593⟩,⟨Z1510,Z5741,Z1510,Z1510⟩,⟨(R u49 Z2520 49),(R Z6869 u44 44),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),(R Z7782 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z745 79),Z4911,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),(R Z6100 u122 122),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,(R Z7132 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1129,Z5156,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6448 u122 122),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2988,(R (R (R Z7247 u18 18) u82 82) u122 122),Z2988,Z2988⟩⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,⟨(R Z1389 u92 92),(R (R Z5569 u90 90) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2293 u112 112),(R (R Z6731 u18 18) u82 82),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3201,(R (R Z7651 u92 92) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4670 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5783 u48 48) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z7833 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u15 Z766 15),Z4980,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1862 104),Z6156,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2815 63),(R (R Z7175 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2109,Z6548,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R (R (R Z7278 u18 18) u44 44) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4396 u90 90) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1419 u20 20),Z5615,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2342,(R (R (R Z6759 u18 18) u44 44) u82 82),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z7692 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z680,(R (R Z4714 u48 48) u112 112),Z680,Z680⟩,⟨(R Z1630 u24 24),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2609 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3395⟩⟩,⟨⟨⟨Z152,Z3670,Z152,Z152⟩,⟨(R Z938 u20 20),(R Z5040 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,(R (R Z6194 u18 18) u82 82),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7199 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3879,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1277,(R (R Z5495 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2154,(R Z6600 u122 122),Z2154,Z2154⟩,⟨(R (R Z3119 u92 92) u122 122),Z7298,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4454 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1493,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1493,Z1493⟩,⟨(R u102 Z2394 102),(R (R Z6828 u92 92) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z7739,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R (R Z4809 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1735 u38 38),(R Z5934 u44 44),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,(R (R Z7030 u44 44) u122 122),Z2664,Z2664⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),(R Z4884 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R (R Z6036 u18 18) u82 82),Z1809,Z1809⟩,⟨(R u49 Z2713 49),(R Z7108 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,(R (R Z5134 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1989,(R (R Z6224 u18 18) u82 82),Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R (R (R Z7234 u18 18) u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1343,(R Z5539 u90 90),Z1343,Z1343⟩,⟨Z2237,Z6695,Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R Z7633 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z604,Z4578,Z604,Z604⟩,⟨(R u22 Z1514 22),(R (R Z5749 u48 48) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2527 113),(R Z6876 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),(R Z7786 u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z749 79),(R Z4952 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1849 104),Z6108,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u22 Z2768 22),Z7141,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),(R Z5175 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2063 104),(R Z6464 u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3018,(R (R (R Z7252 u18 18) u44 44) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z472,(R (R Z4176 u48 48) u112 112),Z472,Z472⟩,⟨Z1395,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1395,Z1395⟩,⟨Z2302,Z6742,Z2302,Z2302⟩,⟨Z3213,(R Z7657 u92 92),Z3213,Z3213⟩⟩,⟨⟨Z643,(R (R Z4680 u48 48) u112 112),Z643,Z643⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R Z7839 u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4989,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,(R (R Z6170 u18 18) u82 82),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z7179 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5450 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2130 u106 106),Z6559,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R (R (R Z7282 u18 18) u82 82) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4406 u48 48) u90 90) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1464,(R (R Z5647 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2347,(R (R (R Z6763 u18 18) u82 82) u122 122),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7700 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,Z4722,Z690,Z690⟩,⟨(R u88 Z1652 88),(R (R Z5859 u48 48) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2623 113),Z6990,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3413⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3688,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z949 84),(R (R Z5052 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6199 u18 18) u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2886,(R (R Z7216 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3883,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),Z5507,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2160 u44 44),(R Z6612 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3123 u92 92) u122 122),Z7356,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4468,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5702 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6835,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7755,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,(R (R Z4819 u90 90) u106 106),Z710,Z710⟩,⟨(R u102 Z1751 102),(R (R Z5963 u18 18) u82 82),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2672 u20 20),(R (R Z7042 u18 18) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32131 ok32131)
