import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398997528) (lf 57349) (lf 57349)) (node (lf 352291) (lf 113256140750894) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 909832138022010900) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440295513) (lf 8560054939110678544396) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9597722763) (lf 918820090991050768) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 1117002670965456950) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 891817740988891178) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457138689183988937637950) (lf 7969876226739257507860) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321931657363) (lf 117654187327504) (lf 86321931657363) (lf 86321931657363)) (node (lf 67623924949035) (lf 117661166862422) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 1004418178778546244) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 7231952432688632627242) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 963853889584152600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 107764957872136) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930661) (lf 93461307228168) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440987) (lf 7969939303522319876164) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 6442876963) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 100062001020980) (lf 12282290311) (lf 12282290311)) (node (lf 7584096273) (lf 122607492284452) (lf 7584096273) (lf 7584096273)) (node (lf 16711884985) (lf 8560172032700990390284) (lf 16711884985) (lf 16711884985))) (node (node (lf 9887797112474236461066) (lf 13422198800) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11363446580124630417428) (lf 981886979388473402) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1794139) (lf 1004413779524010034) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 846770192460890148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282175639) (lf 9297861658262689251352) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504349) (lf 112157703012428) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 1044957722384859206) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 7969840214434912895026) (lf 3162419) (lf 3162419))) (node (node (lf 10805813397) (lf 109961632186396) (lf 10805813397) (lf 10805813397)) (node (lf 118760746303684) (lf 1004384090159480844) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960495) (lf 882803388063301640) (lf 7449960495) (lf 7449960495)) (lf 3228009))) (node (node (node (lf 10000375941) (lf 13423370336) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 7516717108) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 122610042732580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 945837291111481364) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 981886979388424208) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 1135009369001033786) (lf 100617327796375) (lf 100617327796375)) (node (lf 16913219788) (lf 1004413779926663224) (lf 16913219788) (lf 16913219788)) (node (lf 3195139) (lf 882808885621522468) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210772) (lf 819738699360550936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 1117010363386036310) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 1044950569250971730) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506497) (lf 8707709980683172020280) (lf 3506497) (lf 3506497))) (node (node (lf 778263) (lf 85768349941788) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 891817738975625228) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 1062952873400696840) (lf 16577880243) (lf 16577880243)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 819738698689216528) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 119853210615860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 1004411579695415334) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105597) (lf 8707664924895688933396) (lf 2105597) (lf 2105597))) (node (node (lf 12013707411) (lf 119860189937680) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 119853210615872) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 1004418178241675324) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 1062968266563715108) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1116976278525181976) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 122604941836296) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 828739301008310280) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 7748515319844572790844) (lf 3293515) (lf 3293515))) (node (node (lf 8191210140627507527822) (lf 102258474123310) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315496973) (lf 1004393986301149204) (lf 7315496973) (lf 7315496973)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447)) (lf 89620667195420)))) (node (node (node (node (lf 90119) (lf 918823944650850332) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1117010363385823278) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 1004421474092253204) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259286072) (lf 7453313345080875483148) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 11476787339) (lf 1116978477548142608) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 7896134305132256542774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288921) (lf 1044940128319766570) (lf 6510288921) (lf 6510288921)) (node (lf 2105567) (lf 7969903248337021779988) (lf 2105567) (lf 2105567))) (node (node (lf 85772108734610) (lf 7516979216) (lf 85772108734610) (lf 85772108734610)) (node (lf 103916399648923) (lf 13422690400) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 1044942872669577284) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 7305793452179133595690) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 981868288093667352) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 111063492804616) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144652) (lf 107756703219720) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 100066497658934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908903) (lf 102258876825652) (lf 1908903) (lf 1908903)) (node (lf 1728595) (lf 122608163455012) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 7969903243938975268876) (lf 8389615731) (lf 8389615731))) (node (node (lf 112710479093899) (lf 119852807651344) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 1135009369000771642) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844702937114) (lf 1004421476105519154) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067553) (lf 846774590507466788) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 83570400280600) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 1135019264605814860) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 1004418179181199434) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 7969876243231931924530) (lf 3359031) (lf 3359031))) (node (node (lf 10537312397) (lf 1134992876326256668) (lf 10537312397) (lf 10537312397)) (node (lf 127557845983428) (lf 860278797688422412) (lf 127557845983428) (lf 127557845983428)) (node (lf 7584211049) (lf 846777889042399240) (lf 7584211049) (lf 7584211049)) (lf 3195245))) (node (node (node (lf 1105927) (lf 113260637192270) (lf 1105927) (lf 1105927)) (node (lf 12684976269) (lf 117661166649396) (lf 12684976269) (lf 12684976269)) (node (lf 5973254165) (lf 129755190755364) (lf 5973254165) (lf 5973254165)) (node (lf 68727732019261) (lf 6567788569145960087572) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1140973581) (lf 13422297104) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925142) (lf 136352864600128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16913105052) (lf 1044940129259290680) (lf 16913105052) (lf 16913105052)) (node (lf 3293443) (lf 1044938474622779428) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 819738701508034584) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564859) (lf 138546787516512) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 1062972121699680338) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195205) (lf 7969876246530466807864) (lf 3195205) (lf 3195205))) (node (node (lf 1319055) (lf 109961632677916) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 1004418175020449804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980582643) (lf 1062957271447273480) (lf 16980582643) (lf 16980582643)) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 927825091356721168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32439150206995) (lf 138546787385396) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441649815) (lf 1004418176765280294) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072813) (lf 7453313349478921994260) (lf 2072813) (lf 2072813))) (node (node (lf 14161436819) (lf 138551887888400) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242387992) (lf 138546787385408) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 106994141370981130044981282) (lf 1044957721713770556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7969795171841569341478) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 109961364242456) (lf 6107144219) (lf 6107144219)) (node (lf 5167947781) (lf 12818087944) (lf 5167947781) (lf 5167947781)) (node (lf 16040960235) (lf 1044912086343319560) (lf 16040960235) (lf 16040960235)) (node (lf 3342673) (lf 8560181066288524214332) (lf 3342673) (lf 3342673))) (node (node (lf 6509830173) (lf 7516618798) (lf 6509830173) (lf 6509830173)) (node (lf 112713566560397) (lf 1004400583371014164) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 801717702841630732) (lf 7986667575) (lf 7986667575)) (lf 10939121680)))) (node (node (node (node (lf 548883) (lf 6442827811) (lf 548883) (lf 548883)) (node (lf 10773348927598900822020) (lf 136347495694382) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948877) (lf 1062954525352886292) (lf 7583948877) (lf 7583948877)) (node (lf 16712130777) (lf 7231970430594467725324) (lf 16712130777) (lf 16712130777))) (node (node (lf 13624500363) (lf 13422149648) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 9150548930943806783542) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441666201) (lf 860290894866645042) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056415) (lf 8707836061681529323540) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 138546787516432) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 138551887888496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 1062972120760156228) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 8707746001783609655338) (lf 3162411) (lf 3162411))) (node (node (lf 10478020867438799962124) (lf 1134990677303361560) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486430125394151096454) (lf 118760074313736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484331) (lf 129749620129800) (lf 16980484331) (lf 16980484331)) (node (lf 3490145) (lf 8707836095766389784658) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 102265520914490) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 102261024309300) (lf 1400875) (lf 1400875)) (node (lf 63228026183699) (lf 108864469516324) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255266907) (lf 8560262104693537964044) (lf 8255266907) (lf 8255266907))) (node (node (lf 13758472325) (lf 138546787024912) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 7896125300132025040954) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698504347) (lf 1062972119552196658) (lf 14698504347) (lf 14698504347)) (node (lf 8658034753) (lf 1062947375842476068) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 83567179104280) (lf 1253401) (lf 1253401)) (node (lf 11658900734477227950108) (lf 113257214640206) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 8560262125584258891826) (lf 3359035) (lf 3359035))) (node (node (lf 270363) (lf 900822190524940316) (lf 270363) (lf 270363)) (node (lf 99739700883462732043010058) (lf 860288693293219852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 945857082320945160) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 117660831187030) (lf 4764803079) (lf 4764803079)) (node (lf 1941645) (lf 963882476215304244) (lf 1941645) (lf 1941645)) (node (lf 186922882859028) (lf 1004400584578973734) (lf 186922882859028) (lf 186922882859028)) (node (lf 14020102025499227553852) (lf 7453232284685629177876) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10035172900632860393480) (lf 119852807749648) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 112157702848576) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 972885277557686308) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 837753097870065688) (lf 119309428007061) (lf 119309428007061)) (node (lf 96718788228421268288241696) (lf 105015977697340) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257865) (lf 1062968272133914712) (lf 15638257865) (lf 15638257865)) (node (lf 3162439) (lf 7969903268128231079992) (lf 3162439) (lf 3162439))) (node (node (lf 1269903) (lf 927827291588378652) (lf 1269903) (lf 1269903)) (node (lf 5167996997) (lf 1044912086343999500) (lf 5167996997) (lf 5167996997)) (node (lf 16913465586) (lf 666609713080860684) (lf 16913465586) (lf 16913465586)) (lf 3539325))) (node (node (node (lf 1188963496839159814) (lf 83570400100368) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 63225878437907) (lf 109963377115190) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 1044957720237375526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056891) (lf 8707691946493453205524) (lf 1056891) (lf 1056891))) (node (node (lf 1946329107) (lf 112156629106704) (lf 1946329107) (lf 1946329107)) (node (lf 16711622809) (lf 112163608592460) (lf 16711622809) (lf 16711622809)) (node (lf 1876163) (lf 891820491177246788) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 7453331373773036159014) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 918817893310365720) (lf 10537361547) (lf 10537361547)) (node (lf 1026932878649893058) (lf 105014769303560) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943819) (lf 801722100888010760) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 7969939299124273365052) (lf 3424597) (lf 3424597))) (node (node (lf 4362346513) (lf 112155286831150) (lf 4362346513) (lf 4362346513)) (node (lf 13758931085) (lf 860290892853379092) (lf 13758931085) (lf 13758931085)) (node (lf 16712130743) (lf 891789696731217932) (lf 16712130743) (lf 16712130743)) (lf 13423370256)))) (node (node (node (node (lf 1204357) (lf 100060054863924) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 837769590141796404) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583948817) (lf 122606686879780) (lf 7583948817) (lf 7583948817)) (node (lf 17249018073) (lf 8560136003903971360780) (lf 17249018073) (lf 17249018073))) (node (node (lf 42333143965709) (lf 138546786975760) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 1116992771199991862) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311374549144) (lf 1004410480989077554) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023615) (lf 972868784883023908) (lf 2023615) (lf 2023615))) (node (node (lf 3691175943) (lf 702645109048705048) (lf 3691175943) (lf 3691175943)) (node (lf 1548349) (lf 9150512914241415659596) (lf 1548349) (lf 1548349)) (node (lf 1941733) (lf 1004418178912763974) (lf 1941733) (lf 1941733)) (node (lf 3440943) (lf 7748461271151486107698) (lf 3440943) (lf 3440943))) (node (node (lf 10537361557) (lf 85769423536156) (lf 10537361557) (lf 10537361557)) (node (lf 128106595147973) (lf 129755190755336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484301) (lf 846770192460890120) (lf 16980484301) (lf 16980484301)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 10939531328) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 112155286831156) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970954113218) (lf 122609103093796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599003) (lf 801722100888141844) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973575) (lf 100062001020944) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 963872581281824826) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980336845) (lf 1004410481391730744) (lf 16980336845) (lf 16980336845)) (node (lf 17249050873) (lf 945857082320945188) (lf 17249050873) (lf 17249050873))) (node (node (lf 48932092846101) (lf 83569326587928) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100906021021) (lf 981902372954128470) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 1062972121162809418) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 7453331383668640809016) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 9150422815860589019164) (lf 221207) (lf 221207)) (node (lf 129206509478091) (lf 1004406080392364044) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056435) (lf 882808885621522440) (lf 2056435) (lf 2056435)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 136350381572192) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 113257214492724) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 47834326425623) (lf 882810541465698342) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072827) (lf 6936741465019331723284) (lf 2072827) (lf 2072827))) (node (node (lf 3422740499) (lf 138546787123216) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023607) (lf 113257214492736) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004411581171810364) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 1044946171204288548) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161576596) (lf 927825091357048856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 581699) (lf 127558314950719) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 1062977070374420584) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342663) (lf 8560262128882793775160) (lf 3342663) (lf 3342663))) (node (node (lf 1564823) (lf 85769423945756) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 1062972117002059788) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543)) (lf 3473791))) (node (node (node (lf 5033271307) (lf 85765396856848) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 100063074844726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 860288695306485802) (lf 1777753) (lf 1777753)) (node (lf 1007727) (lf 7969840197942238478356) (lf 1007727) (lf 1007727))) (node (node (lf 3556974613) (lf 981897974504865808) (lf 3556974613) (lf 3556974613)) (node (lf 67624059232307) (lf 113263120220238) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 909834883244310596) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 7969876236634862157862) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 927825092565123096) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 122607894986760) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 945837291111350280) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599))) (node (node (lf 10805805208) (lf 13422690350) (lf 10805805208) (lf 10805805208)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1062926485121433612) (lf 16577781943) (lf 16577781943)) (lf 10939662352))))) (node (node (node (node (node (lf 90117) (lf 1116982327987077144) (lf 90117) (lf 90117)) (node (lf 417827) (lf 113257214492718) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 1004413777510744084) (lf 131405532684431) (lf 131405532684431)) (node (lf 66527500640313) (lf 6936777489418304241676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403029131) (lf 927827290380009488) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322978) (lf 7896125297933001785398) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348761) (lf 909832139498405930) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 8560172037099036901396) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657349) (lf 117655261069328) (lf 86321931657349) (lf 86321931657349)) (node (lf 67623924883483) (lf 1117010368754810966) (lf 67623924883483) (lf 67623924883483)) (node (lf 8929278100447367282850) (lf 972885278027612228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7969822195638356869162) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 963853890657894424) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 122608700391432) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930637) (lf 97859890610184) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473755) (lf 8707809066472044118084) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 6442999860) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 100063074762804) (lf 15503646887) (lf 15503646887)) (node (lf 1513271053890732108) (lf 105015708942372) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 141303956054201) (lf 8707745985290935238668) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9887797112474035109892) (lf 112155286732816) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11363464594523139899412) (lf 102261024358458) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12765696389844703002698) (lf 945860937054306354) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105473) (lf 972870983906312228) (lf 2105473) (lf 2105473))) (node (node (lf 14429659287) (lf 83567179055128) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 1117004865827766348) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1062958376529264710) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 8560136024794692288562) (lf 3227955) (lf 3227955))) (node (node (lf 10805813389) (lf 963856087936040988) (lf 10805813389) (lf 10805813389)) (node (lf 127556839325892) (lf 105012755988492) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943823) (lf 972875381952888840) (lf 16040943823) (lf 16040943823)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 13423370352) (lf 13221601413) (lf 13221601413)) (node (lf 1548459) (lf 136347495432244) (lf 1548459) (lf 1548459)) (node (lf 5973368901) (lf 127556167467044) (lf 5973368901) (lf 5973368901)) (node (lf 16846250171) (lf 972858889278357524) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 102261024309264) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 112163608428608) (lf 135801968418983) (lf 135801968418983)) (node (lf 14631403676) (lf 1004418177973239864) (lf 14631403676) (lf 14631403676)) (node (lf 3219847) (lf 891816085010481188) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252196339615170568) (lf 900819991233216536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 119854284406874) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 1044957723190165586) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 7305793459875714990136) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 85769423683612) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 1004411577950584844) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 945863679390810120) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 891803995751956615) (lf 83567178874896) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1466419) (lf 119854284357684) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 909832139229970470) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050813) (lf 6936804515414115024916) (lf 17249050813) (lf 17249050813))) (node (node (lf 14161191059) (lf 13422559248) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 119854284357696) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 972882535489667132) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 1062977062656868388) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 1134990677303099416) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 105013292728328) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 846753699786227720) (lf 8255266891) (lf 8255266891)) (node (lf 3342667) (lf 7969876248729490063420) (lf 3342667) (lf 3342667))) (node (node (lf 2214830105) (lf 4295393326) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 860280997248581652) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896951) (lf 8559955859918876213260) (lf 7986896951) (lf 7986896951)) (lf 112161125400643)))) (node (node (node (node (lf 155655) (lf 981874339434151964) (lf 155655) (lf 155655)) (node (lf 1315079680977813508) (lf 119853210615854) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1071978770998018190) (lf 1044940126843371540) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872496543862660726840) (lf 7969822179145682452492) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13624270987) (lf 3490037776) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 927841585239539766) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901657) (lf 1044957720505810986) (lf 8120901657) (lf 8120901657)) (node (lf 2105535) (lf 8707773011286746021908) (lf 2105535) (lf 2105535))) (node (node (lf 83572884127876) (lf 136347495694352) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001394393267) (lf 136352864600160) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 1044957722250641476) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 7748515309948968140842) (lf 3162407) (lf 3162407))) (node (node (lf 85835946946058649289785356) (lf 981868289167409176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 122609103093768) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408012) (lf 111055640756232) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375457) (lf 8707908146763358076998) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 100066497790006) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 109963645501492) (lf 15637880999) (lf 15637880999)) (node (lf 6107619411) (lf 107764957872164) (lf 6107619411) (lf 6107619411)) (node (lf 8389615707) (lf 8560199054298754662412) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758472331) (lf 6442876944) (lf 13758472331) (lf 13758472331)) (node (lf 31339772796951) (lf 109963645812794) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569931) (lf 1044940128856637490) (lf 14698569931) (lf 14698569931)) (node (lf 8658067521) (lf 882803388063301668) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 1116976278525034520) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 963883576398102606) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 972888583004946506) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 8560172053591711318066) (lf 3506487) (lf 3506487))) (node (node (lf 12684861589) (lf 6863008536317934354460) (lf 12684861589) (lf 12684861589)) (node (lf 1663051) (lf 1004393985764278284) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 882806686598234120) (lf 70926084186217) (lf 70926084186217)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 113262784675918) (lf 1006706695) (lf 1006706695)) (node (lf 15906201741) (lf 13422559284) (lf 15906201741) (lf 15906201741)) (node (lf 186922882973764) (lf 129757338239012) (lf 186922882973764) (lf 186922882973764)) (node (lf 1711438235534573676) (lf 6789149498030877360148) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1140973577) (lf 112155286831120) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651826838) (lf 138551887888448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1044957721445335096) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1062952873400696868) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007063) (lf 819738702581776408) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564855) (lf 1135043453861691504) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098150) (lf 1044953873624399960) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227973) (lf 8560172056890246201400) (lf 3227973) (lf 3227973))) (node (node (lf 1564833) (lf 1135017067730141212) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 972882532268441612) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980582629) (lf 1062960569982205960) (lf 16980582629) (lf 16980582629)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 963853888912556048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878454323) (lf 136347495825460) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164807) (lf 972882534013272102) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980484285) (lf 7748461254658811691028) (lf 16980484285) (lf 16980484285))) (node (node (lf 7748434236364146507923) (lf 927853678659469328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 136347495825472) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 1062954528037240892) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 8707664934791293583398) (lf 3424537) (lf 3424537))) (node (node (lf 3959644179) (lf 1117002668952191000) (lf 3959644179) (lf 3959644179)) (node (lf 11953940561512599404548) (lf 14965571592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846266603) (lf 1062926485121237000) (lf 16846266603) (lf 16846266603)) (node (lf 3227987) (lf 8707755018878469062716) (lf 3227987) (lf 3227987))) (node (node (lf 2214797329) (lf 100062001020974) (lf 2214797329) (lf 2214797329)) (node (lf 15906480331) (lf 860288693830090772) (lf 15906480331) (lf 15906480331)) (node (lf 16712130803) (lf 828739301008506892) (lf 16712130803) (lf 16712130803)) (lf 100066497314832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531310) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 138546787385390) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302231057) (lf 1062930883168428052) (lf 5302231057) (lf 5302231057)) (node (lf 16712130745) (lf 7453331359479384997900) (lf 16712130745) (lf 16712130745))) (node (node (lf 7453250302387237781643) (lf 6442827792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 981884780768084022) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043033) (lf 846774592856358962) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056383) (lf 8707908119275567382548) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 702645108243398680) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 7896134317226884448332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 909835989198389318) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 6936804531906789441586) (lf 3244331) (lf 3244331))) (node (node (lf 10478020865789331144716) (lf 1116976278525575192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466154191170060422) (lf 122610042732552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726093) (lf 801731996492808200) (lf 15906726093) (lf 15906726093)) (node (lf 3514795) (lf 8707908156658962727000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 102265521045562) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488267) (lf 102262098051124) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020456222074355730) (lf 122608834625572) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 8707836057283482812428) (lf 8255135803) (lf 8255135803))) (node (node (lf 13758603405) (lf 100059853537296) (lf 13758603405) (lf 13758603405)) (node (lf 65424633258023) (lf 918836586081779770) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119067) (lf 860290895269298232) (lf 16846119067) (lf 16846119067)) (node (lf 8657969249) (lf 846777889042399268) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759301653) (lf 109961363750936) (lf 31337759301653) (lf 31337759301653)) (node (lf 11658900736126696718364) (lf 1117005965339394126) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911047) (lf 1044957722653294666) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 8707908135768241799218) (lf 3440955) (lf 3440955))) (node (node (lf 270359) (lf 7896044218846057807900) (lf 270359) (lf 270359)) (node (lf 99740291179273090748661770) (lf 1004403881369075724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896947) (lf 972878680487821320) (lf 7986896947) (lf 7986896947)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1117010366271782998) (lf 2617368583) (lf 2617368583)) (node (lf 129754989936780) (lf 112156629106740) (lf 129754989936780) (lf 129754989936780)) (node (lf 1761367) (lf 860288695038050342) (lf 1761367) (lf 1761367)) (node (lf 1711436586065690684) (lf 7969741118750436147220) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1204243) (lf 6442975248) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 1117004865827602496) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 882808887433527356) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 1044942872669356068) (lf 3211529) (lf 3211529))) (node (node (lf 119309428072601) (lf 9297996766251510611992) (lf 119309428072601) (lf 119309428072601)) (node (lf 11806492703664705601568) (lf 107764958093380) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016101) (lf 1062968266563772504) (lf 16712016101) (lf 16712016101)) (node (lf 3211591) (lf 8560199078488010473528) (lf 3211591) (lf 3211591))) (node (node (lf 1564827) (lf 927827292662120476) (lf 1564827) (lf 1564827)) (node (lf 7315497035) (lf 1044957718492545036) (lf 7315497035) (lf 7315497035)) (node (lf 16644980964) (lf 6124985642184786214924) (lf 16644980964) (lf 16644980964)) (lf 3359103))) (node (node (node (lf 1188963496839159812) (lf 1116976278524854288) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 92484965266054652776169490) (lf 918834384642506806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061571222) (lf 1062954526560845862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056887) (lf 7231970434992514236436) (lf 1056887) (lf 1056887))) (node (node (lf 3556941843) (lf 112157702848528) (lf 3556941843) (lf 3556941843)) (node (lf 136351858475160) (lf 112163608723532) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876131) (lf 891820484734795844) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8560136018197622521894) (lf 3490077) (lf 3490077))) (node (node (lf 12550643867) (lf 918817894384107544) (lf 12550643867) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 105015306240008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 828743699054886920) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 8560262131081817030716) (lf 3490133) (lf 3490133))) (node (node (lf 6509830161) (lf 6442975278) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 846758100181942292) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880279) (lf 909804095509135372) (lf 16577880279) (lf 16577880279)) (lf 112161125400592)))) (node (node (node (node (lf 1335429) (lf 102259078152244) (lf 1335429) (lf 1335429)) (node (lf 56628003266567) (lf 100059853537332) (lf 56628003266567) (lf 56628003266567)) (node (lf 7584096333) (lf 105014769303588) (lf 7584096333) (lf 7584096333)) (node (lf 17249018041) (lf 8707709956493916209164) (lf 17249018041) (lf 17249018041))) (node (node (lf 9887580933094851559428) (lf 100059182432272) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 109963645550650) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354006220952) (lf 891817741525762098) (lf 136354006220952) (lf 136354006220952)) (node (lf 1958111) (lf 1044926379994693668) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 900805697581842456) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026805) (lf 963882476886474828) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 972886383981690950) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 8560118010396182773810) (lf 3457327) (lf 3457327))) (node (node (lf 10537361549) (lf 819740897712701468) (lf 10537361549) (lf 10537361549)) (node (lf 128107668906183) (lf 129757338238984) (lf 128107668906183) (lf 128107668906183)) (node (lf 1135037413930598604) (lf 882798990016725000) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342691))) (node (node (node (lf 2483200005) (lf 10939662400) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 117653516058676) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 115461539381284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980598971) (lf 828743699055018004) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 1116992771199516688) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 981886979791339578) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698520733) (lf 891817741928415288) (lf 14698520733) (lf 14698520733)) (node (lf 17249042680) (lf 972878680487821348) (lf 17249042680) (lf 17249042680))) (node (node (lf 48932092846089) (lf 83570400329752) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091037) (lf 117655261151318) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 972892981051457618) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 7748479288848530505784) (lf 3375425) (lf 3375425))) (node (node (lf 221199) (lf 9297996768450533867548) (lf 221199) (lf 221199)) (node (lf 113813212455051) (lf 882810539720867852) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990867) (lf 909830483788398600) (lf 1990867) (lf 1990867)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 702645106632753168) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 981902372551442484) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038939215151174) (lf 882796792805621798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598973) (lf 7231925398996240449556) (lf 16980598973) (lf 16980598973))) (node (node (lf 5570453523) (lf 112163608428560) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 1117005965339246656) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 909832140706365500) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178765) (lf 1062960569982205988) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850667668) (lf 963853888912883736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 127556167467103) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 666609712007053320) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 8707836081472738623544) (lf 3162443) (lf 3162443))) (node (node (lf 1826967) (lf 1116978477548699676) (lf 1826967) (lf 1826967)) (node (lf 59928551710733) (lf 105013292859412) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147507) (lf 7305577262904345001996) (lf 8121147507) (lf 8121147507)) (lf 3506559))) (node (node (node (lf 2885902347) (lf 837755296490422288) (lf 2885902347) (lf 2885902347)) (node (lf 102816619585683) (lf 1116992771199598646) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288983) (lf 860290894329774122) (lf 6510288983) (lf 6510288983)) (node (lf 1007711) (lf 8560136008302017871892) (lf 1007711) (lf 1007711))) (node (node (lf 1946329093) (lf 113256140750864) (lf 1946329093) (lf 1946329093)) (node (lf 33539064422427) (lf 113263120351310) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990891) (lf 1004413780731969604) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 8707745999584586399782) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 927825093638864920) (lf 12550627467) (lf 12550627467)) (node (lf 12027736546106338197510) (lf 105015977410568) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 972858889278226440) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 7969903274725300846660) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 112156629106734) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1004410478975811604) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 6567788564747913576460) (lf 16577650871) (lf 16577650871)) (lf 89620398735384))))) (node (node (node (node (node (lf 155653) (lf 837759151358033948) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 117654187327534) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 1004418175557320724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259417176) (lf 8560090967907697573900) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 11476770955) (lf 85768349646864) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 918834385984782390) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 945860936517435434) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105591) (lf 8707745989688981749780) (lf 2105591) (lf 2105591))) (node (node (lf 702645114753925252) (lf 1117010363385823248) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 119860189986906) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1004421477313478724) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8560118005998136262698) (lf 3260709) (lf 3260709))) (node (node (lf 33537051025421) (lf 9150548914451132366872) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023060679) (lf 108864469516296) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630988) (lf 101158828146696) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490139) (lf 8560262135479863541828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 10939662388) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1116992771199516724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256589733904) (lf 122607894986788) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 136904835801273) (lf 8560181039900245147660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9887797112474236461060) (lf 113254932578320) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11363464596172608667668) (lf 102262098100282) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12765570287405265141786) (lf 1004418177570586674) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8658067577) (lf 1044928579017981988) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 963853888912736280) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 1135019264605683788) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 1062972120894373958) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 8707709977384637136946) (lf 3375413) (lf 3375413))) (node (node (lf 12684894365) (lf 85768349843484) (lf 12684894365) (lf 12684894365)) (node (lf 1044953874296258756) (lf 76972189581324) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911055) (lf 1044932977064558600) (lf 16040911055) (lf 16040911055)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 112161125564492) (lf 13221666949) (lf 13221666949)) (node (lf 1400973) (lf 138546787123252) (lf 1400973) (lf 1400973)) (node (lf 5973368853) (lf 127550328922148) (lf 5973368853) (lf 5973368853)) (node (lf 16846119099) (lf 1044916484390027284) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 102262098051088) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 13422559296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16913219740) (lf 972882535221231672) (lf 16913219740) (lf 16913219740)) (node (lf 3227907) (lf 945859281344233508) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107194376) (lf 7600878297068635340824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 1117012562409160794) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1062964973599031378) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 7453367412465659838520) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 1134992876326354972) (lf 1319067) (lf 1319067)) (node (lf 8634058124478226456770) (lf 909832137485139980) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 972885277557686280) (lf 16846315699) (lf 16846315699)) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 109961363521552) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284441139) (lf 7516979252) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 1004413778718703654) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050861) (lf 7231952420594004721684) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013723795) (lf 13422690320) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364184) (lf 7516979264) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843811) (lf 1004421476776607804) (lf 843811) (lf 843811)) (node (lf 3490065) (lf 6936777503711955402790) (lf 3490065) (lf 3490065))) (node (node (lf 1946378251) (lf 963880281621315608) (lf 1946378251) (lf 1946378251)) (node (lf 1728707) (lf 81370235961352) (lf 1728707) (lf 1728707)) (node (lf 8255266859) (lf 882782497342062600) (lf 8255266859) (lf 8255266859)) (node (lf 3211601) (lf 8560172059089269456956) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 112155286732846) (lf 2214830097) (lf 2214830097)) (node (lf 13758980293) (lf 1004396185324437524) (lf 13758980293) (lf 13758980293)) (node (lf 7986798679) (lf 8707529812508821061644) (lf 7986798679) (lf 7986798679)) (lf 10939531331)))) (node (node (node (node (lf 286727) (lf 89620667432988) (lf 286727) (lf 286727)) (node (lf 1315106070263537698) (lf 119854284357678) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8781650092016033906830) (lf 1044916484390510612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070709319761976) (lf 8560117989505461846028) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 11476885643) (lf 102258474074128) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 9150512902146787754038) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769369) (lf 1062954526829281322) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056439) (lf 8707809040083765051412) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 138546787385360) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 138551887888480) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 1062957277017636932) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 7969876238833885413418) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 83570400690200) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466157489772093634) (lf 115461539381256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590604) (lf 118753161674760) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408225) (lf 8560262138778398425162) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 918836589504331834) (lf 872488965) (lf 872488965)) (node (lf 1908921) (lf 918836583665713204) (lf 1908921) (lf 1908921)) (node (lf 7718232147) (lf 107758515421220) (lf 7718232147) (lf 7718232147)) (node (lf 8389615675) (lf 8707773006888699510796) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 7516618768) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508531) (lf 109963645943866) (lf 65424767508531) (lf 65424767508531)) (node (lf 16846119123) (lf 1044957721042681906) (lf 16846119123) (lf 16846119123)) (node (lf 8658034801) (lf 972875381952888868) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 819738698689445912) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 963883577471844430) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 1004421477716131914) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 8707746006181656166450) (lf 3522871) (lf 3522871))) (node (node (lf 12684861581) (lf 819740898383806492) (lf 12684861581) (lf 12684861581)) (node (lf 58829174300683) (lf 860280996711710732) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194665) (lf 891813885987192840) (lf 7584194665) (lf 7584194665)) (lf 3309933))) (node (node (node (lf 1543577607) (lf 113257214492707) (lf 1543577607) (lf 1543577607)) (node (lf 1548429) (lf 13422690356) (lf 1548429) (lf 1548429)) (node (lf 186922882973716) (lf 860280998456541222) (lf 186922882973716) (lf 186922882973716)) (node (lf 14020102025499227553852) (lf 6936723450620822208532) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1140957193) (lf 113254932676624) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 963882476215304256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1062954527768805432) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 909834881834975268) (lf 3326211) (lf 3326211))) (node (node (lf 101715631349909) (lf 9150404799263056248856) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806208975238779568160) (lf 122605479125012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098148) (lf 1044953867785855064) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293509) (lf 8707746009480191049784) (lf 3293509) (lf 3293509))) (node (node (lf 1826977) (lf 918820092333621276) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 1004421473555382284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138555110080740) (lf 972892974139195400) (lf 138555110080740) (lf 138555110080740)) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 981868287690473488) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32439284424723) (lf 138546787516468) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 1004421475300212774) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072765) (lf 7969822183543728963604) (lf 2072765) (lf 2072765))) (node (node (lf 1220629) (lf 963882476215304208) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 138546787516480) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 1062952873400983612) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 7969822193439333613606) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 1135017067461705752) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 105014500835336) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 81366276538376) (lf 15906726091) (lf 15906726091)) (node (lf 3375445) (lf 8560199080687033729084) (lf 3375445) (lf 3375445))) (node (node (lf 4362346521) (lf 102261024309294) (lf 4362346521) (lf 4362346521)) (node (lf 13758980237) (lf 828743701672427540) (lf 13758980237) (lf 13758980237)) (node (lf 16712130791) (lf 846753699786424332) (lf 16712130791) (lf 16712130791)) (lf 102265520603152)))) (node (node (node (node (lf 1106053) (lf 6442999854) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 136347495825454) (lf 1368103) (lf 1368103)) (node (lf 7584096335) (lf 1062972117538930708) (lf 7584096335) (lf 7584096335)) (node (lf 136905775325369) (lf 7748479264659274694668) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155085) (lf 7516569616) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 100063075106870) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903761928345) (lf 1004406082942500914) (lf 136903761928345) (lf 136903761928345)) (node (lf 2023663) (lf 846767993437601828) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 6715317487938654404632) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 927853679867445324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908965) (lf 1004413780866187334) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 7231952437086679138354) (lf 3309867) (lf 3309867))) (node (node (lf 10478020867438799912972) (lf 1134990677303492632) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486466157489704943750) (lf 127556167467016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 828753594659684360) (lf 16980484325) (lf 16980484325)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 112161125400640) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1135009369000722484) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 111063492804644) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 8707908114877520871436) (lf 16980599027) (lf 16980599027))) (node (node (lf 918820095354028164) (lf 109963377033232) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258007) (lf 927843784262795322) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 1004406083345154104) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 882806686598234148) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 918817891967991832) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 1135020364117311566) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 1062960575552520266) (lf 16040911015) (lf 16040911015)) (node (lf 3244349) (lf 7231970454783723536440) (lf 3244349) (lf 3244349))) (node (node (lf 270351) (lf 837755299040804892) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 860290892316508172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 1044936275599491080) (lf 7718199347) (lf 7718199347)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 119857706958938) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 112157702848564) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 1004403883113906214) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711438235534458940) (lf 8707610881700160389140) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 3422724115) (lf 7516717072) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1135019264605519936) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 1004410481660166204) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 1062957271447273508) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278484) (lf 109961363849240) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806492703664705568800) (lf 122608834625599) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241481) (lf 1062972122102333528) (lf 15638241481) (lf 15638241481)) (node (lf 3227975) (lf 8707773031077955321912) (lf 3227975) (lf 3227975))) (node (node (lf 1826971) (lf 963856088607408156) (lf 1826971) (lf 1826971)) (node (lf 5167996941) (lf 1062954524816015372) (lf 5167996941) (lf 5167996941)) (node (lf 16913416420) (lf 6789068428839538032652) (lf 16913416420) (lf 16913416420)) (lf 3383707))) (node (node (node (lf 1138699) (lf 1134990677302771728) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 927841584031465526) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061472918) (lf 1062972118746890278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056863) (lf 7305757411287486660628) (lf 1056863) (lf 1056863))) (node (node (lf 29139004497941) (lf 1117004865827602448) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1117004871196672076) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 8707709970787567370278) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 9150503878454858579992) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 122607492284424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 846758097832804360) (lf 16846250187) (lf 16846250187)) (node (lf 3539285) (lf 8707836083671761879100) (lf 3539285) (lf 3539285))) (node (node (lf 6510092321) (lf 7516717102) (lf 6510092321) (lf 6510092321)) (node (lf 15906480269) (lf 1004406080929234964) (lf 15906480269) (lf 15906480269)) (node (lf 16577880247) (lf 972854491231846412) (lf 16577880247) (lf 16577880247)) (lf 119857706909712)))) (node (node (node (node (lf 1138823) (lf 4496818228) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 109963377033268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510190609) (lf 122606955348004) (lf 6510190609) (lf 6510190609)) (node (lf 16712016089) (lf 7453367388276404027404) (lf 16712016089) (lf 16712016089))) (node (node (lf 81000833945388945089052676) (lf 102258474123280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538661720085) (lf 918836583665762362) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117012018962432152) (lf 1004411580500721714) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1958079) (lf 1062940778772611108) (lf 1958079) (lf 1958079))) (node (node (lf 10268893331) (lf 702645111196188696) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 963882477960216652) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876165) (lf 1004421477447696454) (lf 1876165) (lf 1876165)) (node (lf 3506479) (lf 8707691962986127622194) (lf 3506479) (lf 3506479))) (node (node (lf 12684861595) (lf 837755296490618908) (lf 12684861595) (lf 12684861595)) (node (lf 128107668906181) (lf 860268902083624972) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 828760191729549320) (lf 1957999) (lf 1957999)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 119860190535770) (lf 4630683653) (lf 4630683653)) (node (lf 15772115115) (lf 119852807749684) (lf 15772115115) (lf 15772115115)) (node (lf 1089988771729391762) (lf 122609640030244) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315739) (lf 846758097832935444) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 102258876825616) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957911) (lf 981886980865081402) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980336797) (lf 1004411580903374904) (lf 16980336797) (lf 16980336797)) (node (lf 3162371) (lf 1044936275599491108) (lf 3162371) (lf 3162371))) (node (node (lf 84626873552489231146975240) (lf 1116976278525083672) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138551150198940) (lf 1117010363385905238) (lf 138551150198940) (lf 138551150198940)) (node (lf 9076870068535266164902) (lf 1004421478253002834) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 7969840217733447778360) (lf 3408193) (lf 3408193))) (node (node (lf 778267) (lf 109961632284700) (lf 778267) (lf 778267)) (node (lf 129206375243915) (lf 882782499154460684) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990835) (lf 972880879511109640) (lf 1990835) (lf 1990835)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 83565970915344) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 117654187327540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103366625961301253300994070) (lf 1004410480183771174) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598973) (lf 7969795161945964691476) (lf 16980598973) (lf 16980598973))) (node (node (lf 10134659219) (lf 113263120072720) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 117654187327552) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1004413780195098684) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 972892974139195428) (lf 3195149) (lf 3195149))) (node (node (lf 972878685320454294) (lf 83569326686232) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 680003) (lf 129755190755423) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 76968229961736) (lf 8255283307) (lf 8255283307)) (node (lf 3195211) (lf 8707908139066776682552) (lf 3195211) (lf 3195211))) (node (node (lf 1564815) (lf 1134992876326617116) (lf 1564815) (lf 1564815)) (node (lf 7315497029) (lf 122605478903828) (lf 7315497029) (lf 7315497029)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495)) (lf 3539327))) (node (node (node (lf 5033385995) (lf 85766202163216) (lf 5033385995) (lf 5033385995)) (node (lf 133602945163411) (lf 109963377377334) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901719) (lf 882810541734133802) (lf 8120901719) (lf 8120901719)) (node (lf 974959) (lf 8707709960891962720276) (lf 974959) (lf 974959))) (node (node (lf 3557007381) (lf 113257214492688) (lf 3557007381) (lf 3557007381)) (node (lf 67624059232299) (lf 1117005970708299854) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925283) (lf 945863686705791044) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 7969885243834116915238) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 9150512885654113337368) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504384708614) (lf 103360468844552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1044916484389896200) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 8560199085085080240196) (lf 3359067) (lf 3359067))) (node (node (lf 303139) (lf 112157702848558) (lf 303139) (lf 303139)) (node (lf 131405532717255) (lf 891817739512496148) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 6936723446222775697420) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963859940656201752))))) (node (node (node (node (node (lf 548869) (lf 89620667170844) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 117655261069358) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 972882532805312532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259417144) (lf 7231952416195958210572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624254603) (lf 85769423388688) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 9150503894947532996662) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967257) (lf 972882534281707562) (lf 8120967257) (lf 8120967257)) (node (lf 2105583) (lf 8707754996888236507156) (lf 2105583) (lf 2105583))) (node (node (lf 702645114753925252) (lf 119854284357648) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550600218) (lf 119860190117978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 1044942878508122180) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8560136020396645777450) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477269) (lf 9298122867041077215256) (lf 33537319477269) (lf 33537319477269)) (node (lf 118210990497927) (lf 122608834625544) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 103358119837704) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 8707836088069808390212) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 7516741684) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 1135007169977434164) (lf 1515687) (lf 1515687)) (node (lf 1513271052682756112) (lf 105015977410596) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 9445854497302006923448) (lf 8707754992490189996044) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537246859) (lf 117653515960336) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 1116994970222854202) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 972882534818578482) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067569) (lf 828760191729549348) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 83569326538776) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 1117004865827897420) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 945866978798223434) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 7305793456577180106802) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 85769423585308) (lf 103914386137229) (lf 103914386137229)) (node (lf 127557845983430) (lf 122604942032908) (lf 127557845983430) (lf 127557845983430)) (node (lf 131407344877774) (lf 1062947375842476040) (lf 131407344877774) (lf 131407344877774)) (lf 3178861))) (node (node (node (lf 107762072780933) (lf 112161125695564) (lf 107762072780933) (lf 107762072780933)) (node (lf 1941675) (lf 112163608428596) (lf 1941675) (lf 1941675)) (node (lf 5570600981) (lf 127558314950692) (lf 5570600981) (lf 5570600981)) (node (lf 2072701) (lf 1062930883167944724) (lf 2072701) (lf 2072701))) (node (node (lf 113259295359110) (lf 1116994970222805008) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 13422690368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553096503452) (lf 1004421476508172344) (lf 138553096503452) (lf 138553096503452)) (node (lf 3252619) (lf 972880879511109668) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462613) (lf 7896026202248525037592) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 136347495825504) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 1062964968028889170) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178821) (lf 7748515317645549535288) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 109961632546844) (lf 1319063) (lf 1319063)) (node (lf 8043708269824413548682) (lf 945860934504169484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16309182643) (lf 1044942872669356040) (lf 16309182643) (lf 16309182643)) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 918817891967762448) (lf 13745036271621) (lf 13745036271621)) (node (lf 63225610018867) (lf 136347495694388) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804250415303) (lf 945860936248999974) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249050813) (lf 7305739396888977145876) (lf 17249050813) (lf 17249050813))) (node (node (lf 12013756563) (lf 136352864600080) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242404376) (lf 136347495694400) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 942187) (lf 1044940129527726140) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 7231925408891845099558) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 109961364111384) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 122605478772744) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 891789696731021320) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 8707746011679214305340) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 6442876974) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 860285395295158292) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 765688905285795852) (lf 7986798647) (lf 7986798647)) (lf 89620666875920)))) (node (node (node (node (lf 155659) (lf 89620667564060) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 7516979246) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510207053) (lf 1044957719029415956) (lf 6510207053) (lf 6510207053)) (node (lf 16712130793) (lf 8707691942095406694412) (lf 16712130793) (lf 16712130793))) (node (node (lf 13624369291) (lf 4295344144) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 963870382258569270) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043081) (lf 1004403883919212594) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056431) (lf 8560262109091584475156) (lf 2056431) (lf 2056431))) (node (node (lf 85772108734596) (lf 136347495825424) (lf 85772108734596) (lf 85772108734596)) (node (lf 7010609527555859234970) (lf 136352864600176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 1062957271447494724) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 8560172049193664806954) (lf 3326247) (lf 3326247))) (node (node (lf 10478020867438799962132) (lf 1116976278525444120) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7896134315035445444742) (lf 122609640030216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314358860) (lf 127550328438792) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440993) (lf 8707836091368343273546) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 981886984287633466) (lf 1409359877) (lf 1409359877)) (node (lf 15570763942) (lf 963872580610506804) (lf 15570763942) (lf 15570763942)) (node (lf 7718264915) (lf 122608700391460) (lf 7718264915) (lf 7718264915)) (node (lf 8255332411) (lf 8560235083095773691916) (lf 8255332411) (lf 8255332411))) (node (node (lf 112710479093893) (lf 136347495333904) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 1135017069743407162) (lf 31339772698647) (lf 31339772698647)) (node (lf 16846119115) (lf 1062954527366152242) (lf 16846119115) (lf 16846119115)) (node (lf 8658034785) (lf 1044932977064558628) (lf 8658034785) (lf 8658034785))) (node (node (lf 7896026202252887867526) (lf 837753097467363352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11658900736126696767516) (lf 981897974907617358) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15638257863) (lf 1044946177043005514) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 8707755013380910923826) (lf 3277113) (lf 3277113))) (node (node (lf 6936696433977169445004) (lf 837755296893321244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291233317385855918146) (lf 860285394758287372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8657969257) (lf 909828284765110280) (lf 8657969257) (lf 8657969257)) (lf 3342701))) (node (node (node (lf 2617319431) (lf 117658683703382) (lf 2617319431) (lf 2617319431)) (node (lf 1941693) (lf 138551887888436) (lf 1941693) (lf 1941693)) (node (lf 186922480205844) (lf 860285396503117862) (lf 186922480205844) (lf 186922480205844)) (node (lf 1711438235534573628) (lf 7231871355800711905300) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 2214731785) (lf 117653516058640) (lf 2214731785) (lf 2214731785)) (node (lf 1515577) (lf 112156629106752) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1062972119954849848) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 945863679390810148) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394325) (lf 9297978751853001097240) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806492703664705601592) (lf 105013293342740) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 1044957723592818776) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 7969885253729721565240) (lf 3342661) (lf 3342661))) (node (node (lf 1269911) (lf 918820093407363100) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 1044940126306500620) (lf 1679437) (lf 1679437)) (node (lf 138555110080740) (lf 1062977062656868360) (lf 138555110080740) (lf 138555110080740)) (lf 3506557))) (node (node (node (lf 1188963496369373188) (lf 83569326358544) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 63225878470707) (lf 7527109351664846848054) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571270) (lf 1044940128051331110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980484285) (lf 8560117993903508357140) (lf 16980484285) (lf 16980484285))) (node (node (lf 1677893651) (lf 981896874993221648) (lf 1677893651) (lf 1677893651)) (node (lf 136901614297241) (lf 927853686846767180) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 1062972120223285308) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7231970444888118886438) (lf 3375389) (lf 3375389))) (node (node (lf 10537361555) (lf 7896125281440327368728) (lf 10537361555) (lf 10537361555)) (node (lf 112713432342661) (lf 122606686879752) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726059) (lf 747678904554258440) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 8707773033276978577468) (lf 3391829) (lf 3391829))) (node (node (lf 6509830169) (lf 102262098051118) (lf 6509830169) (lf 6509830169)) (node (lf 15906480325) (lf 1004403881905946644) (lf 15906480325) (lf 15906480325)) (node (lf 16712130775) (lf 882782497342259212) (lf 16712130775) (lf 16712130775)) (lf 10939269136)))) (node (node (node (node (lf 1138821) (lf 10939662382) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 138546787516462) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510206993) (lf 105014500835364) (lf 6510206993) (lf 6510206993)) (node (lf 17249018089) (lf 7969840193544191967244) (lf 17249018089) (lf 17249018089))) (node (node (lf 15944059559941) (lf 136347495284752) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286629) (lf 1116992771199860790) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354006221000) (lf 882810542271004722) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023647) (lf 882796790993436708) (lf 2023647) (lf 2023647))) (node (node (lf 3691175955) (lf 6862891440528599253016) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 927853680941187148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 945864786217418822) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 7305739413381651562546) (lf 3359023) (lf 3359023))) (node (node (lf 86322065875085) (lf 85768349794332) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 127558314950664) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676941) (lf 828755793682972680) (lf 15906676941) (lf 15906676941)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 117658683621440) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 13422297140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 111057050353700) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 747678904554389524) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 963870381587218448) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 927843785336537146) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 882810542673657912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 891813885987192868) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945329673) (lf 963853888912785432) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091067) (lf 1117005965339525198) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 1062960569982378058) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 7305757431078695960632) (lf 3277117) (lf 3277117))) (node (node (lf 778273) (lf 837755300114546716) (lf 778273) (lf 778273)) (node (lf 120410416455883) (lf 846753702135431180) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023667) (lf 1062950674377408520) (lf 2023667) (lf 2023667)) (lf 3375481))) (node (node (node (lf 4765048839) (lf 10939662432) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 113256140750900) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003847) (lf 860290894061338662) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599021) (lf 6789167512429386874900) (lf 16980599021) (lf 16980599021))) (node (node (lf 5570207763) (lf 136347495432208) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 113256140750912) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 891817742196850748) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 972888576092618788) (lf 3293449) (lf 3293449))) (node (node (lf 972865490711134356) (lf 918817891968090136) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 565315) (lf 115461539487826) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1062977068226936936) (lf 16712016073) (lf 16712016073)) (node (lf 3293511) (lf 7969939296925250109496) (lf 3293511) (lf 3293511))) (node (node (lf 1237135) (lf 9150548916650155622428) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 1062926485121916940) (lf 59928551710789) (lf 59928551710789)) (node (lf 16913465572) (lf 6936642381429482881036) (lf 16913465572) (lf 16913465572)) (lf 3441023))) (node (node (node (lf 2885787659) (lf 85764994203664) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 100062001102902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 860285396771553322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 7453331363877431509012) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 963883575726948368) (lf 1946361877) (lf 1946361877)) (node (lf 33539064487979) (lf 963883583377424462) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 909834889686761540) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7453367402570055188518) (lf 3359007) (lf 3359007))) (node (node (lf 12550627475) (lf 8043708241229526974488) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 105015708942344) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250155) (lf 882786895388639240) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 8707908141265799938108) (lf 3408215) (lf 3408215))) (node (node (lf 10805813401) (lf 13422559278) (lf 10805813401) (lf 10805813401)) (node (lf 1062962225558880396) (lf 882810540257738772) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781975) (lf 1044912086343516172) (lf 16577781975) (lf 16577781975)) (lf 10939531280)))) (node (node (node (node (lf 1204359) (lf 119852807651363) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 918834384642424884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583932433) (lf 105015306240036) (lf 7583932433) (lf 7583932433)) (node (lf 16712016057) (lf 7969876222341210996748) (lf 16712016057) (lf 16712016057))) (node (node (lf 9887797105876965343236) (lf 4295393296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363464596172608782356) (lf 963872580610555962) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 136354006106264) (lf 909832140035276850) (lf 136354006106264) (lf 136354006106264)) (node (lf 1827007) (lf 828755793682972708) (lf 1827007) (lf 1827007))) (node (node (lf 10268893319) (lf 702645112269930520) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 9150548943038434689100) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1044943978019749958) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 7231970451485188653106) (lf 3522863) (lf 3522863))) (node (node (lf 88521223348365) (lf 85766202359836) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044953874296258756) (lf 666609717040283660) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584210991) (lf 846774590507466760) (lf 7584210991) (lf 7584210991)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 13423108192) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 6442975284) (lf 15771984011) (lf 15771984011)) (node (lf 1089990970752647314) (lf 118760074313764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315707) (lf 882786895388770324) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 109963645501456) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669491) (lf 9150566947541339553850) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980222109) (lf 909832140437930040) (lf 16980222109) (lf 16980222109)) (node (lf 3187075) (lf 1062950674377408548) (lf 3187075) (lf 3187075))) (node (node (lf 84628054144109948558278664) (lf 1134990677303001112) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 1135024762163822678) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1044950575089516626) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 8560136028093227171896) (lf 3440961) (lf 3440961))) (node (node (lf 188431) (lf 963856087936139292) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 1004410478438940684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 1044938474622779400) (lf 16577880275) (lf 16577880275)) (lf 3506553))) (node (node (node (lf 13355901063) (lf 83566373568528) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 117655261069364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 891817740720455718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050861) (lf 8560090972305744085012) (lf 17249050861) (lf 17249050861))) (node (node (lf 10403094675) (lf 117661166649360) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 1117010363385823296) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 945860937725395004) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 1044953867785797668) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320454292) (lf 83570400428056) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1614019) (lf 105012755791880) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 801717702841434120) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 7453367414664683094076) (lf 3244363) (lf 3244363))) (node (node (lf 1826959) (lf 100059182432302) (lf 1826959) (lf 1826959)) (node (lf 5167947789) (lf 860278798225293332) (lf 5167947789) (lf 5167947789)) (node (lf 8121147479) (lf 7748299120674179547148) (lf 8121147479) (lf 8121147479)) (lf 10939293712))) (node (node (node (lf 5033517067) (lf 109961631989776) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 109963377508406) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401625) (lf 1004410480452206634) (lf 5973401625) (lf 5973401625)) (node (lf 974943) (lf 7453367392674450538516) (lf 974943) (lf 974943))) (node (node (lf 83417800140907063963435012) (lf 1117005965339246608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 117661166731350) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 945863680263340100) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 8707773021182350671910) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 9298086838244058185752) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 122608163454984) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 1062930883167813640) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391835) (lf 8707773037675025088580) (lf 3391835) (lf 3391835))) (node (node (lf 319523) (lf 1117004865827602478) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 1004411578487455764) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929)) (lf 963877532842246168))))))
set_option maxRecDepth 524288 in
private def p28188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8247eb500f8686403a80bc363202d40161ac9004a0170d7c8054fc386be3f0a1bac51706e9103626c840c9f2f0d8c7cb437386be0dca1b8c35f06e10f361b183cc878f0d8c1e343c586c60f122ebc2090bad101e26c8406880b1364202440b89b2102a163c34b058d0b2e1a582ca859b0d2c166443986ca10e218bc349062d0c461a48310861f0d241874225840a089253dc20714f50a061048280850b0824142443b86ca10ea1c9c361072511de26b847688eb135c23a447389ae11ca162c34b05890b261a582c885130824144428384120a0a143c209050d09061038240872b0d841ca439186c20e421c6c36107190e3e1b0838e87930d8c1e443cb86c60f2a21fc365087d11be26b846e88e3135c23844b789aa12da84cc3612131425e1779096a0cf0d948334fd589ae3f52804c20920111d6e1a5875aa14701147de50a18a2a173a84fc1ab02111dee0a0878f0dd71ef4375472b8e561e4c3bd509d82e606ba3cfc51b0f3d426e03083a4a133018429d8394a12f0d2c2f881210591425626686b709b5408620d9020a1271adc24480f720f640748475091863a41d221ec3650879423e0f3831d02ce063a846c6af090e41ec0f48795031e1bd63a286f4a0eb07d483a508b82da18cc21584a6a11318ec188508789ae125a842c48b090e11f44c0508386960484162508183d241fe26686af207a181483ec78f0f771ef43dd507b899a07a426d50799b7e35a40c48d7c887b171c21e507782e2029c0d7443d81d210f270ace151bae111c7085075899a1adc26d901306a541ce0b4842b094941c61b185790a053f660218fd886270d24189506f838a073c0aa437787ca0dda836c1cd03b60552835c0e3087d41a626b849aa0cf135426b84388a7314e429a86a084ef080c13b5065888a111c6e2506383ee0552830c36501c610f282fc63b062541761b2843ca0b7148c028854900de41663d186d78f121b5a82bc0bb04bd0c561a48314a0ab0d2431d8314a0a71a9432750518a121522521c20100ee08e2512c48509062c2a49ec94d125b24b449e8a1b05c6289249ec2d705b6290a496c94d127a24b416c8930a09f1a343418626a09b1a9c327504b824611ca38ac35b0ace1c548225049838a073c0ab5047869216e42de8310a08b080403f82388e9b1e243a65043838a073c0ae46e98f121ba2820c66d0ba140fe07e818ea07b121c26d503b8b3e0d1c05d825ca0731aac1a841978166029c0cb8059005140de1ab83dd0a1a0daa81ac0771fe940ce2878561040201dc7f782370e221bfa818c6350d721a82817c36109b2135c1ca502d827604dc732502b80fe08da390c7c30e41057e28185c90b35056e0ad81c702bd11060748440856f0d1415b502980660dac03590278da61d22808c34120214096019836a84fb00a47da827d0591408e04383c6a043108420a88eaa03f1cec38bc7d50e2d40763c686f18f961bc280dc12302b918d631b86350a0540662b885a6a02f021c1e45015810e0f2a809c7410f231e4c3c8501183ea0d52807c63302da0c12806c4d506921914350500b808a0dca804c5c701d20a12803c5b70a0617b42e94ff189d23fc42c642118a160842802c52900ae0df2801c20f200301b47ffc7010da71f1436941a781c201040d3810c9ffb01447fdc13100dd3fe63d587029fef01040d480b48d8f1c0c36386df1feb00b41f080cd013d3fce1288e0a9fe31e9c3e18796841b07f41064fef83fa00dc1094fed8abe16227f5c5610b113fa61b5858d1fcf1d2c3d5c7b50f553f8e2d685469fc314647ad8fe31d7614747a4803f1fc11b2e3a686cb1fcb1c1c1074fe38e0e1b2c3a68ebb0a3a3d2401f83570a0a0f741b54fe18a0a083a3adc5fb025a0b2235fc75b0d7e1bfc1074fdf8eb61f0c3a34fdd8e961b1c3d58fdb8b5a16227ecc3f106ed3f5e2e28645050d3f562fd812d08e51b9e38287b10dcd3f4e30786170d413f0e0218372821f1bb43c987be8213043c00c81089f5f0f4c003458f86c63eba2c5c58f09be162a7d7c57901220f221bac35f073a0dd27cfc4e10a8d067e06f80dd03c1065e0cb819f014e078406e8205016a00a40cb819f1f3d1c3e1048fae800f001c0018fc28813136420446cf8d9e1c3a3abc70d0f121d5a7e8c7c30eb53f3e1af83768ea31afc3a84fbd86be3ef2388c7c30e213f36011810c9f971d4c3ae4fc9824607827e3c00700023f16291837a8f3f0fbc1bb46c38d861e7a3a9c6c30ea53f0e2af83b28ed71d7c3da876a9f830d7c1ba471587661c8c38a4fbf8eb61f0c3d34fbd8a3a0dda3b0c0e102191c8e36587608e171f0c38547138e461ed43894fbb8a4a15227dcc0e302193ede093812b00513ed609481250051047e08f811d00513ece26a83b708110d4e1a0835294f7022412045d781c20a122e8c5d709de17424a6c94d14f60b8416a894094f7253453d82d312c1253616f82d105ba25327d8c489090e261623d89849f5f03842de8284963f25d45918483163d3eb60fb812102b93eae7d58f5507c63d127d5c3db07b23d327d4c3e31ebd083e0fe820e9f4f3cfc2d68f409f4b2bc421088da9f472c2420e88e49f4301647cfc05d03c13e76175812102b53e5e0218f969f3701040864f999f323e6c01680311ba13e6e7cc8d6d006e356a7ccc02f006a00ec6ae4f9787d20dda7cac1f506a1) (ReplayFast.packedGroup 6 0x45c2156d17b03b2072c15681548667148c82842ad807e144410987050e6e1bfc390917b18a645d4627917f226214fc30e8515115e174c2e885b10b76191c63380db04ee0b64156904118ae0ccc3e28a3ea307118c83051818a5e0e4a8bfc1d9039605728bdcc5322f608ba8bec0e3021545ee1a5893d0aae45e61a59177943a24cc16b8a36a2eb0d241a591738b7a0a0a395c18306790ae615c872b08c145c67e0804502a945be2dd906aa2db18840ab516b86521e4a893c1c903a2449a8b4d169146e0c7c515516986460ca454d47298e521cea8b3c7430fa523768b388dd15f2106447148dd8842105446e516791ca2bec20b8b08a1cb171487251659472227c20e8a3ea2c718b432851618076082a8afc1cf096d45760918156a2b7022c04083f6a2b301bc8abcfff04251cb6354872c860b059c3168304a2ab0cdc82a42b98bd2046c15c50c1864a430257ecb0f082a2bf28a9c1e902d2407680e84daa2a30b6c08985e1057128964b38a2515fd453e243896aa29b04b423b514ba2962c0c2468964a2971204241896aa293177c304514782de06ba8a2c48d163d3e3e7c78e3307b23e1a55ec62d0c562af28a1c62b209945060f683290d560b741a850af869205cc0f04b3782e60c52487c48920e923fe47f8b47121e105c59b48ff91fe108420c8b3291ff242c20a88fe82e305c406190aea27f10845855113a2260daa877c33921dd41fe0fa907ea27744ec485890f083623d289ec17320bd44de89b84bf227744ec20e8421164d44ee5a3841f164544de89b890aa2730b4445d5137921e106c25f88f4a26b16f487651338b7a174a898c151045d44be0f8903b0d6a1c5c39d8354a25b05a481f512b8a32173a894c04f043d3f5e3468fd70591449e05981aea01f0994807512581c20a02891c12d08e9431e09184748e5b431c26d42b7856e1cb43e95121a17e0642860c1670c5a43040c8511f82a204227f4c04f0a4a3fa288ed0bf0c9d446e0918f94a233098c1645117813e4456371874ea2271524888c6c30e91443e2449094a21b010c3cf510b8c8608f418a51098dd61cfc1aa51078706101a882c4ed220713ec2e950f5847643d2880c7790f1d43fe28a85d2a1fb1dfc3c650fb86a6064487cc6f30e8143de23b846f0246127a87ac27b005143ce0b78171005143c62dd9060a1df05cc82a50ed8a3a174a875c6e30f5d43a61208252a1cf17cc35050e58b821a82871c54921c31b0c38050df8072028a86ec5770481436e3218314a1b3059c18e8190a16f0cac85b50d78a3a3f027e4c4d71f914356355835321a71944535c7b10e79299e0818101005122be53588af14cd434636187a8915f108445750cf8e121d3a866c1d702a9432e7da82caa193191425b50c78f1a1ec432750c582420b22861c0410169430632890bf8dea1f4285ec1c903ae055a85dc121059542e628d8370a16f1aac1a950b58a760e4a254c1690c5612a2859c50f216342947fc858ca15f0eec04950ad86fe101a855c0f7031d42a61bf840b214f1a5423a508b83ce420635a8352a0ff1adc1a9501da03a0642376c6ed0e8141ce0b4862b20af10ac253503d8c56129a81cc1d702b940ae3d8878ca0530fdc1db84c4a04b04540a04fe98d921bea7e2c1c30f353e561bf84748fbb1aa426d47db81d2171c14347d9802a007c08641978082065a13ec34b04f9057e28c815e8faf0d5c7f447d5890e41fa3e5c35720511f2601890028f8b121c84047c3899e41ca3dec6af20791ed6267908a8e2b01fc38a437786c60dda3d9c34720ad1e4e1a090388f130d5c81247858ace40aa1bec3591f8908460fe821084e7080c139420b83fa082a1aac34106a909761a3825c8473080411c4237840208da1a2c35906f90ae61a282b8843f07fc10f421d83fe087212fc34704bd09661a3825887670d6c1d94261868e098212dc34704b5084e0fe821284f3080c13c4275840609d23a2c3411f290d461a08350869f0d041a7434d86820d321b5c35706d50dee1ac837a88670d7421944a5899e1292254c4cf0951128e26784a28df31d1437c47438e8a1d0a396c7450e591c7e3a2871e83871e4c0e147738f261dca379c7930de51ce63c987848dcb1e4c37246ed8f261bb2009c73900251c2639c87088dc71ce437146d98e721b62364c7890d911b863c486e08e371ecc38d47718f7a1dc2393c7bd0e4d1de63de87788f631f2c3e4477f8f961dfa3b7c7cb0edd1e5e3ea87968d9b1f54366477d8faa1df2398c7d50e611ca63ea87288e6f1ec439b472f8f621cba3b3c7b50ecd1d7e3da875e8e6b1ed439a46df8f6a1b7a3b2c7c50ec913a63e184e88d7b1f0c35e46818fb21a023e9c7dd0d011e6e3ed86808f331f5c34047978fa61a02274c79709d11bf63cd84e88df71e6427441c38df6070a37cc6fd03851bde37c81c28d9b1bdc0e140138d9a004a364c6c900251b1636280128d831b0400946bd8d7a004a1a1c0451f9d0c161a18304860f0d0c18344a7899e129a22dc4d108b5117e268845e88bb134422e446189a211821d8c35b07610ed61ad83b4875f0d6c1d744db899a136a3cfc35f0f3d42560fa9094a1130d248444fd986be3f62825c4d7209541c61039070a0bf0d2482f506b86ca41aa808c6b7202141162b39044a0470d8c81144418b8e110280ac363202942962878fee9faf)) (q (ReplayFast.packedGroup 6 0x326a133c2671a0e310c6ab803f172a46b45e783e30d961e228d6c03f235a34bc1eb87890e9e1c241138213051a33228d7c085048146b68ce8d1f00a200fc1a591af041e005437f82250ea246b28d7c087233a347c028803f044e083c66487070dae01bc09a80b50352302a8d6c4f50a3e405c1fc837a971b01dc04f4267a35a46bc5c08b9904ce2e245b18b8d0ac22dc25c6c267171246f42d885b5171946d63618546971b00fc1a58b8d041e1c1c3a6836b07c646d45af51bd807e0d5c8df82032381099e01f8357237e080c1eb855f237a099c8e0d1450df946fe8ce8523170946f61eb803f2377084c8dcc70714df1d341b5426786920d2c135826714dd46be5b491ada33a46b46788c31235e348a8dbc6cb06d546be01f91af041d46b68ce91ad185631241d185ad07ba2bca8dac4ab010e10fc1e5801f09ea08928d9c033235f1c1c3a69036a35b148c0288031234b083c37f87070e021d4436b86c323470df403691a18832151a8a2c709041d345e018852300a20d2c36886ff0f3a01bc108854902620b842ff82f319992d8e1a48b1f8af2024412042018a3a0802349c3d30b11080615682010d261a648ce81d908f211d41a58fcf002a0064022822516c613dc82e844517192ac658f8b1b228a25ba528c22905591a4e10082ad06962e443498531073a08944a6c01506e51a4e15681d9039646cc10082ad2346089c8ce8b85172a2ddc29186930bfe3f3c8518b6900562d8c285829b235d1a4e8ce8b8503ba1a742058349069625347e78b69002a005c0158043044a08445af84f50dfe0f241208fd117122dc41fd80790513159c1d94201a3460ab45288693233a07641a4869d03ba1a2c0e5834b0d32102c68b900b1f860dcc0ab8015002e0064015822509ea13dc298824107920a248d28201044e189c58f8ab11a35345e8ce91ac963f114c58f8481090a25c2349c2ad233a1a740ee834b08161a4c7e78015002e0894477c4f507911a4e156919d03ba1a741b8840b073a294422991a30d260d240e9834b1f9e005400b801900560114021822509ea13dc120828920ba468425b82011562345c066842b11dd29461568a5103b2072c8d9cfcf008a2a0e113815494a329448d182ad233a0d2434e81dd06963f3c1b88015002e0064015804500860e74112840b09ea13dc1e48241051246841008a83091e089c49e81dd0d3a102c65d8ab1819a0fec4754a83819a23b2528c2ad069629442988225002a3f3a528d1a30d320ab48ce81d908ea2a0c4b78a511a96346c2918051068a1d643848fcf187e00ac022821101f2301a528c2ad15060d241a58a511f9e005400c822509ee0a22541c1d903960d0c0ab4a518696468c34c82ad233a076423a8a8306922ac44b781371f9e01145f3826514a1468e8d182aca363142c8d7d0e3042146b611483a6a3573ffc10751a989a603040e151a790c20b6443151a5869209045e78b9d17822ebc5af8ba323420a5402883c904220fe437f875106f9468e8ce83490d3a07741a5840b1f9e0dc400a8017003200ac0228043044a13d427b855104820f2414491a107aa08066008d1319062e2461a8c9f06b2080403b8051052a03548cf9160a3432f3c5ce8bc1175e2f145af8ba3175a0d64101829501aa014403f8211233f1b24383519d8696466e29d80610449466637f87070e063f4437087ab0766027c20c8588a32f43e40c75195827601ba8c9c6e1014546462559014a31f033403650d9802e0902639c51d1fb131ae1ee858c98cf16ec2e64c63873a317e28b837098b315b42cd4c578a2e314e0218fce989f01141ba45878f56161a002c003000a08e438982788e3f167c12d871f0fa528d618e8a34982f43ac0514bdf80ee028a5d4c6470ba9290e17b899d8ac2290a156cc1722ea313c1568295051a0a445ef8c5318ae2674178909e96db1b7c381499da2ea313c156829118ae2db4018899d0e0e083c2878c6718e526768ba8c4f055a0a545ef828d18a62db40188c6f18d61b5c3a6899d18b21444631499da2ea313c156829517be0a34629834b05e62db4018813118de076434e81dd0d3214742e9899d09ee16ec0378ba908e601240288f9718be10241ca4c6f8696054415cc62105e50ab6156822d0571319e33585d098c7318c1b5479f8b7643fa15cc2ad22ea313c637850b0f3e316401f82110e0e1c0437486d70e9a1b0c15c834906960dac51b8a1d145609b46318c6b059e0d2c31088af05e61ac42f0813102a218245b68bdf0f7e01cc07f86f303e2026486c4c638892110c5ef8c6701c616ec83584ab18c60f645d4918b83523e6a15ccc59059e0d2c1b5918b05e604c45b6806f00e6013402882b8a31b19a42e842b998de0d2c1d4841f083a11e424885471442297429082b8a3170dac63785ff0a9a462620d841f115544c62dd86690ba91e7e5b6879f18e644c4637850b055a0d2c01882110e0e1c0436b86c3189a17fc179813100de014462f839718d616b42438a64989b16b42a6499d819a01ca3cfc79f008a010c4ce824f18ad26765ef8ba922ea313c1a481cb03a60c640c481af133a0bdc1238c4c9353267c4ce831f1351461e06688a0a30b17fc1795131a26245ee28d83ef06e145c62918051068944c66398c6f0b5a2932156d17b055a316411787c583b2072c3e2839d02b91f1628b81d90396) (ReplayFast.packedGroup 6 0x1d0c1aa519d8d620d52613cba3183e0934613828b04020aa41a4834b14320bdc1228c1a9f9730ec0718fcaa00713b48e54ff986920d2c50c8a1b063a266a7e5c1a90219348e385821c9a2713dc277855897830d248d746c78d8e0802528c04f00dd1b1e10a822e8d7f006401180b489bf0d242b791ae87e7149438086c31fc50ab637f87070e021d4436b86c3234509267fc85888403092426f850b0d7e0ab410787010d86345c363820117820fa41f98a5117310ab6363820117820fa41f986bf0492137c28583cf055a46746918d130b5a157c697c58919e345143d74bc199e21afc12484df0a16083c38086c31782345e2918fe29783092435f84df0a160ab410787070dc21b5c678919d170a2f047fa80cd001201b2678cd170d7e092426f850b055a46745ea8d2319e22e6268fc7070dae463a68bc6c707de0802678c051191303348014ab780da41642a34a5189be092428582ad233a348c68b8d350a4601441fd875106f51b1e35f86c71702137c156919d19e2148c124850b00a24692363c6bf0492137c285820f0492137c2858201079e46e235fc249007e00dc0188b5f170208041f98249006200dc01f84df04020ab48ce8b8116be2e145cc83e906fa2e2226fca51055a09241008b950062137c36386bf1aae0fcc8f046bf94a22e5426f86c70d7e341c7e5874f0e12473c12446bf94a22adc26f86c7055a467468f8b95049200c410083cf07d234bc1fd91d5191201fc35f83b2a3ab091426f46bf8d7e0922363c24914a208048b6850f07e6355a26fca51172a2f3c3638d5723aa137c8ec51d594a21b1c6ab8249172a00c410082ad23aa091c64485671a5e0f9c8f0d1c71a0e084c8678fcaa3b32944156919d1a3e014410083cf09ba45b41f38d2f07f601e48e9837aa3ab29443638d57179e09245ca8031041e2944156919d1a3e08041e786ff0e0e3f443a68fcb1a0e0f9c69783fb00f20eca7e5c249006208041e7836a8d8f29445e78b951f9634bc03c86c70492143c8e7c031041d3f2e5288249179e143c5ca803116c6322410780770d8d3f1e3708ff4956f15842af8c8916c634ba124c249239d001617b800486fb0fec7d78fcb1f8d09268ec837d0002294410082ad233a0d2434e81dd188630c46408c2b23aa0fa460d840b186a09242d683fb0166309c55b8ad9063a274a8ecc37d0402473c64091e0a39f0df45d1802d16d10df610091cf06fa47648f0cc2b07e631228ecc37d239e294410083cf055a46746218c3118560fa48ec51df975a2d8c5e251db8a46151a1bec37d189208041e78a5118860ab48ce8c3123b6306c8eec56123ad476e5288c43055a46746188201079e2d8c8eccc350abe475e28385230b5a151c868858886fb0df41238c1a86fb473c5288201079e0ab48ce8c43186230ac5d183e700ee30d41fd856707661d743a9837d00a22da28eac3cf07d20fcc61a8c490abe0fec03f837d23a73f2c1d951d1802a3f028e7ca511886142410083cf055a46741b587490d861d3c36c87470ea230c45b491a380a2148c8d151cd8b7641728e2c2f718f9080615682290401320601f8c80a37f18742ac517980ee01e463e8b6319ed099e019874f0e921b64361806f05b64142100c20104ce45b68b6850b0a1230aa8b6cd070a22310a133c20104ce0ab28acc4f50b35352e06d86bc9a3714648e64cd78cd2166a65dc1152292043e0878140990300cc5b446cb8a3219a48e643698a3219a42e6426784ce471c8ce868b0d321b2c6158c43186232042ff8cbb0262335c3138495148e0da482d8b6899af32040ec81cb23a245b265dc2670d96471c640919d197647443108b6917b630fc1d28137126532ee13386cb238e467461183a322f132068e38519233a30ac8df8c1f06920d2c6408bdb23a2308c2e985d109ee13ec3358225184e00748ed82411835320622385d30b7630ea5b9c03f16e6084a5fec05100dd1b2e13391c7233a47545fe803b04ce471c8ce86cb19ae084c383874d06d647642248c811a36456465d4cd799ae47145ca4cd780a2335c69f8cc90892352c8acc621231934fe01d813522b12ff613391c7233a475c3658bfd19ae302c69f8c6f1992473c1238c889a7f076434c8475074a352c524845521e234fa8e7d1db049e339a66bc03f0cd2474a5fec6cb007e14648e3919d17fa084c383874d06d6476464091cf1977467465d91db049e335a8edc34906960bdc5148a1914560b6416b83a5115e125449751d984962d8c5e083d91a25471601f91c50425475e8ce91d599e2341c5c08523069600c402882130e0e1c0436b86c300de152409885ff127a0bcc65b51d38a46146410987010d8615242ff91cd8b36472e27d85cea38f46fc8e38c2b192e0a4414a828d19a22fdc65b85190cd6472a8c2c1312309471e8e391bf183e473461191d117b60a4c1278c26a3a314648e7c669239547361a4828f05162f6c613866b03560cf28e3c6cb05220a5414685190cd2093c8e351cb869617542e884f7044a0bc48e4c015003e042a8e3ccb317e231bc67184430baa16ec66f46cba37e46743658cab007e083c8e2c7010d860ccc8e1c5ff23192dce38086c30665099e1338c9b237e307c657803f041e46cc5b951c1a366083a8dfc349069646f6141828109ee46b600f822499370d241a59173192d1b2e1a4834b22e6))) (q (q (ReplayFast.packedGroup 6 0x3f2a8f7c4471a1647961f291e4a3db19b426251e98c8e13124bbc903229a350c4bb84d5085647a44c4497789aa13642158976a3d703341fd8868a3d310544c551d59ab2475468591e51a660f6c8f3cc7317a5479626a84d9078e0f1400b84ed1f9d47568ea83d71a65478e26b84d50881478600e83cca3bf038408551d98b7a1752596c4551a41240e26b84d912062cb28eac4d509b2408c7e58bd307c63562589c4d709b22c4c48088ed081e23da589c4d709b2475420b841d1625475626b84d91656104c58d51cb888e470e8a68d42a37301ac04e91af8dbe1b528ccc09f0dbe1b12596c4d709b22cac59d84191201240e4818415084223da481c4d709b22cb420b890294d729ac3274fe5a35601ca537ca6f179a3f948c8c44323522f227f2ca6f179a11245d04d45a3222e82537cbd3233229bc7f286d90f4a470c6a24a6f8a12135c26a849b0bfe19a46a284c10f460f3c53751a989ae135487d5199807e2e9a8c8c447179245362dd9066a26306bc26150fb81c610ea220c365088142d60d584c49fb73f6c5e14fe589ae13640988b6117fa01bc5e1804f1fb742645d54fcb89aa13647ddc56d078919be26a866f0981351628484d709b20ccc5e190991f762eaa678c64502fe0c52675c0612169168626687bd20fa182215bd1110a8d087610e821f0b42178415b4ce780f2157c8cc4cdf8dc23f9266dccf11945335e285820e997f15b41e44cb38af20f2a657c5071a2e43841074cab8262126a651c3e11fb5327e1f080cd0149325e03c83db013d32460a9814b03c105d626081750991323626084c9190b05d425b4c7b80123fd2349c55f0b5a1a4a605c0790abe302a63cc07907b6028a63bc52300a20dea637c525225131ae291854898170f6c1d94c0187c60daa5f8c5fb22991cd61d4838c8663084c19887350e052f1e01b80311ac92ed611d817b061d2ebe06d829104f22f9c1094273975e09cc1488bb484e709cc5dacbb506922eb60d5818684e7144401f82130dfe1c1c38887210e9a09cc8ef8bad18de2f2c2218bc70b762f045ea83d706d52eb601f851104261bfc388872104e62eb48ef8fd10e1608045d882a917e209dc27384e30b6216d410f8bc7001241ac25083b5079e0f5c5ea85190ade335a5f8c2070402003c00580db043e2f1c270851f0a4a0d942dd906b179e128428a83b50a060f5c2b78bd484e7080417b9045178a09cc1548bb118de2f2c2218bc704eb16ec255906a84e709d413984e7001e08e25cec511007e084a37ec72104e504ce09986fd17392f9e39086fe973b09345dd46fd8266309c8ba8201007e14441268baf173a0a5406a8be70dfa2ec25f3c4490f0a2f2a5f1c3d717a91e6e366873a8f0b188482046fd8552084c37f870b0e4209dc271821f009e2d7a2a2c1e721f5137e288803f041d0b961a481ad030f19b419e4133984e45d40c38cd1176a04cc1228c7a82672fc426f8ceb007e1444648829504261c0c3d5856118d6191c2b0844719be16ec2248ce3007e144414a82130e061eac382872f0dfe3f44388870906ae2d4410081ff067e0d2c2ea85d109da14542ff86210a8a339c6598cdb0a4a0aa403f8785208a0f5c4f186fd14360b9412b82ff06020ecc35585b303da04cc8d4879a978319a45b1c5190ba9137e5f8803f0a22324406a829504261bfc5bd84df18f60d5c10081ff009e1af403f8cdb0ada1516223919119bd061e61391750396074c2a28bbb175e2e740d7803f0a220a4410986ff0e0e1c24374818693c70f5c2af858c830f03541ab82011ff20aa41598bb116c6061c17b89e31759061e1a48a29089203dc0c3892e93c708040ff834904de0c744f18219042e1bf435e855b00ea09025b1c0d5069603fc224813105722f2a2a2cc2722ea15148ba8c97052208041a4834b048a31f417b8a19055232dc128822d1a1a3f2c6834b5b826e01ba2a2cb5b17ce111c65185bb0892329c14e8511007e084c38187010f561b0c5b185450c8e19a46578ba98ac231aa2a2c2010ba217542ff861d0a3232ac65785250b5a15125b1cca30b7631dc6428b63178232bc64f855b09da0f5c5d44b5b84020d2c1488b5b17c6111c2248c0105523fe40598a1f113610745104c01990a144401f8c791816084c38187ab1801321626f8c85190714648984c0b999a35146a88c8d0b7618846058bc09803157c1eb8c0098f331e45b18bc11a5632fc27684fb0c42174a63ccc8518f2321c64185bb23221884605c4ed0ba530062c68647048a31e46438beb8c4217425f1c511007e2f8c5b184df17823004608855b09da13ec1eb82130e061eac5d4cba90b192d6e1488511007e08041a4834b05ee084c50c86ff0e0e1c1438082a90dd21cdc3618b5b17d608b41288c0b18223f2e2d68a3296b70bdc388904506920d2c50c820113c20acc15882a904aa085c1ab81ff01aa1af403d8b5b197e09441f68ccd07ba28b25adc44906920d2c50c820113c20864514833f030e0bcc49785ff03da03dc19886ab06aa1d0451585490386155c5ad418782620bc407f88af030e469261ac7430f81309e8ba8c2b1746309c6118fcb17b600f42238449187630fc2dd86210ba6174428284ed0a32191c5e091911892306c61a856107ae1f5a7e5d17518562e8c6138c2318de30fc02084431f9546461f69190a34b1ac48d1c6090f82) (ReplayFast.packedGroup 6 0x347c66b410580460412638c04f0f91311e6238561006e004c2858cda988f02748fc8b4d012a2f944a68252981f146433591d8969b3f2c04e48f781c2041237bc3fb08ad158e22a8cbc813b027437b856311ee0f6c2af8b4d0026141c8d48c0f0c8e16343d686e1192e03345cb4c0f813a1bdc2b180130a0e2d3447b807907b61354262818301461b8c3d7869297a7135438387030dc22f4a47bcb4d0026158c2838c39041e23dc009490388aa240a47bc7010d8623dc605c5071fc52f4e3d580a30b1a060c8f44b978a0e135c5c58b8f00f2157c2d686930f4e1eb47e886e118160ed464b841708562cea5a6c037005a2daa2b1c563005a2e6a2b1c0130ac61d3c3848b4c8ac72e6c69c801317a6312c589807906b607f428586bd041e034c38386d7172e01142b18d1097a71bfc5a64b9796263fec0854b4d99ae312a589c4d709b201440278afb9a4a426463a494d835613548f649078d86345a426c5250a8d1bde04e834300261bdc483884d0a1230ba483c039005a2e0a426c09d0dee21343a786e309aa19a447584c5079e060c0518079187123ae26a88ea909b135442683cf11d719a4260484d8dee0d0c1b58c2e8def19bc1a1801309aa142c01b8669098213141e78183035621343a7836b19f6326466a80790522028c5b686f6909b00dc39ac50b22891c8e29285230df7306484c8c328cdf16f45e0456387b20daa2a1c1f50d6e0d548099094819f44541b5409d8026300c04e80cf17f6142401c83d906d61d1c3a883fb18ee2d9a218c1cd03aa1354337421d89aa2f4c39a40cf86b6004c4bb84d907aa0fec06783ef182a141c2af85ad18162bec426875d1fa21c8c1b686c30f4e1bec2a185850b6217fc32385cc819f2d9c26c80cd11d50276601801303b607345ff821d013a2fec5b380cf182a146c1f78431072e30240ab80cd07aa219c589848311e110c626b84d9129a0e3a067c4d909ae42645f08b67009e00b40678c0503fe01e41ad89770a0e157c218879d1fc510c635e843109d10276601821d09b2135c5ff909917c207fc03c835b002625dc284803907b20dac3a6809d182a157c37d85b120ce10bc602409d807214241b5874f0dc6135433484c5030602740668b66843b07340ea8095172e06bc4838bfb00262d9c1ec80390a12136426b8bff21322f840ff807906b625dc5a684cb009e0dac3a38749229a1c2c7e886bd0d86301410f83b5022e036c2a4854704ce158c356821c920f13544838bd38cda13025cbc4d5172e2fec261890796ce004c26a83ef182a03342d68906972f004c03c850900720f641b587471fa20ed42af8c1509aa19a42624b59809e00b41b5874f0db2463a4bbc4d709b214942918be121322ffa47cc15120d123de26b84d90a4a148c63290991a291d8e26b84d90a4a148c62e909919e91d7e26b84d918da426468e4753806e083a37bc50b1fdd1b7e2de84e581c20a1a22cc4d715fe10545804013802613946a786df08b2342c8a68d430262135c26c8c7317a64794699873507de35643a9810903061bdc690909918e22e5c027802d019a327c8d7806c8def11541fd86f68ea713946a7914d1a861114607473598e607340ea84d5214644c237bc4d709b2122459544e588b2342c28e914d1a86004c09884d709320e5c2728b971a42303c0228c7306ee2f4c699807d819a0fec03e46df8026135433684c50356303c2728d4f026e2e5a272c0130262135c24d8b970c4204d4665445989aa472c607845919d219b485a4459988e144401f914d1a86110c6a784d7002604c424d862119960a5c22c82130e0e1d341b583cf23a911666238511007e135433484c1079e46ea22bc0570a520dea067c4d709aa10ec833801f09ee40ba065c75f181501f626b84d509b223dc21588f880271cd40098d0b0a1a322c69983d70abe240c8e58c0f2352350c2158b9700661e243a3874f1fa21b641da800900dd004e8e18c8b1a660d6c4bb890316b2132c26c86df1a9e2e5c6568c0f20da035c01782cf0c42421c1cb8d2108b2115c1fd805122ae1d8c3ae86d90ea601ac1bd80cf0196139447f80130c1601f43dd86f6a2af1b7c6a78977195a41b43109087191634cc1cb8d2107f61cd460591e6995b14745cb873512ee01140a88fc1199612541cb91331a4232b48ab8c468dab1b4436a87510f560dec26e858ca2af143c018828d22ae2ff236fc51d12ee240c0ed84d7039a136423c84551a4242646388b9702ae05740278045214647bc817801f021a1b7c01680b317a51b7e39a806f0daa1b7c0c180b3193e2f4a8f7c97709ee0bc42e947358e6a2f4c6ac918789aa19a41fa84c08e6b356426a86690e6a342c1f784c08e6b1cd48e58c0e8e6b19a44bb890309aa0d0c8d484c51a8606ac2e88bc119d213dc2de8735195a054424a8ccb172e0a2c8c3434387de146c1a1466f898619bc0d74c8b89ae13546458d4309b247bc1e68023087547be6458d4309f6419a645c4d909aa322c5e98b2d87da408a39ac4d709b2353c39a8b2c991747e47e58095188e094c8f78c0f09aa322c1e781ab0985322e01b8fcb1ab2143c8fc8c8b00ee47d40c18cdf014547d67e58d590a1e47e4645856123ea1b6c37187110f5e26742c682f523e547e626a84d923ef02442bc83cca3eb00dc5c680cd172d47ce323833ca3e316f41434fcb87d6)) (q (ReplayFast.packedGroup 6 0x3cc5b0400d801a01f40d3481f8536084a0d3c5090a7e2d3453791a91a9230f401f8cad042646cc5c7400d8e4614fc006807d169a29bc6518c4b199e207c14682971962069c677481f8a12135c29f8a6f189600fc1098b730e0e17fc36b849b02622ff45cd442f8d5e454a006c00d044e2bda216c42d18420a7464a442d852a0a4c6144345920e1d22006c7230a7e01f45a68345001a10b4020894d03521d845f2442d808230944a681a91852043414580e118410d16019803f16d500362848359017213545898b870ea210b4274800d068a10ac40f442d89ae1354216842f14b52e1e26a874716ab0dac1e78b6e962714242ad855f191630e410991b317152bde29f807d15ee31b45a68ca3045d1d8e098876295ef1c8c29f8b1316aa317403e84d709b202745a68bab2352327c6348c6508aa0fec57b4b558a7e01f45a684431a152c4e589872306f214fc23c839e96272c4c6398baa962714fc079497787de10c2079c09d00fb1c8c03e897701e60a7414d80f91626453422484471a7a33843c28cc2962700ec2858b8319aa416c1d6c5ff208103ce8a689770076142c03e872309ae03cc6808b83088a084c6828707075a1b5c3108cab17f903ce8a6803b0a16135c22484471a7a2e3c07982130c421c1c24d86d71ff925de4bb8985a29a30f2079ccc301da2e3c83680f292ef01f4368c447185d0eb6076837909ae14fc83683a3093103ce83481350bfe416a03ec51d0e463f648a6807c81df25dc625407d81da3e648f2807d16c208741e783ef172e2e6a03ec0ed1f3247941b380ef174e30e403e8c3c81df01441ac80b903fa142c0778bfd20b61b4436c86d30bfe1d443d2870118ee0d142a3821308fa177c356829d053603cc30486bd0f7e1dcc225842d09d20eb48208cdc81df142c0fe80b9026204dc07c80ef04261bfc38086bd0d8615242ff90691a5a01e45e64977819a0fec2d688fc8e471c8c37dc4d709b21bea391c7230a7e02746748b4d0a16313405c84d709aa1364589909912ee33d453789851a4925de26c84d70a162c4c84c8c4d006225da589c53f169a02746748c4d017213546398c5d14de31d44c2c1a909860f3c5894723989a00c428584d709b21c8c3af914d16aa111c4c2909918ba0e5c28e8afba3a20e3a4c2ccf512ef087463991e5079e0fbc6748d151a4a083c03c855f17a51d8e2ff90688e6b00c466b4723888a2bea28fc7350f4902e64c285230a4a1d7c05c8ca30a3e25da05cc5230a4a02e40ed84d70d2e136429f8c550ec62d34391828d18c24264165870f18a11d8e29185250ebe147e28f8d1d0ec5147e05c85230a4a147c68f8b8718aa318414d872298c302e429185250a7e02745a68ce90e460a3414b8c9d034e33625c3cb870a3e347c05c85230c4214742e985bd193a0a5439140b98a46149428f89850ebe34643b18d1f18c2089c05c4d1f89ae13641cb838c9a33148c2928d191a3b111c57d4d198a4614944c2875f01722e1e29f8ca316992bee8a68b548b0b1d2c3d58584930b148c292914d130a2d542218762930b148c292853f229a2d54222809d18e633a205cc5230a4a14fc05c875f130a02746748afb16aa110c639876296df06a42614afb8a7e26148d48b4c930b076c0e680b901da056429185250ebe315409c86970a7e1a243138603131e135c4c240b98a4a148c62a84d70172478c6268afb01da04d48368b550932111c3b183970a4a148c626802f09ba1c8c639821317861c1c06686d700e52d5626b84d918d2426468c4afb8a4a148c05c853f013a2d34674879b81c2462a174c4d701da41b424d42ab89ae126205cc52315f625dc15580b9005e2e1a05cc0b90e450aae292851f09ae135426c9099071a40bc1cb801f0ec6111c21d8c6881732bec4bb85250a46315426e851f09ae136410987070dae02e484c8b6f026a347205cc5250a46315426e82130e021b0c382872f0e0e1b5c37486ff0e422bec836897709c6132c5aa8c9d01aa09e413b82ab189a04d407f906902ce17fc2a682e900e634fc35a831d03ce02e43cd835295f7076c34b82c90a4a148c26e851f0e462bec0988c4d0062084c38386d71a3a3184037804904493476817804900dd313626b84d9170e42645b74afb8a4614fc076872309ae41a424c85ff14de2bec626803f00621d8c1cb8b86989b137410987010d86313262ac4d709b232f484c8c549a1746a46344ce989ae13647ed4cdb8062013c665d1ab00dd1c8e26b84d90e4532b68d48ca319860a3414b8ca5034e3382651c62111f12f965f2828d052e32525f2ccb50522323a5d0c6d90eb129be04e8ba1230e29bc5df4ba186862d3604e8ba1169a461c60a4b4d97ca004c5ee850b013a2e845a684ed0a3a2fec01f8c8b18060f5c1b587350e9d322e26a84d9010e0f325f2c55f0ac2300c8fc8be4969b2d345ee809d1742004c6458c7317f5327e26a84d907d2408a645c50b09aa136401f8c8b1806408c1e78c979fba0daa645c1fd0a1625dc1ae803f07ae0dac3a384e90b621d2436190510bfe174a589c78922223f8a22cc4d709b2116457b409d813a3f2c5894883910a220c20a8886969b45346024b13969a2c4c04e801323f230742b0850719461eb4370903516d5311e8889050969b312c589c013169a311c5894afb89ae1364292852315f52c4e01b8b9b1626) (ReplayFast.packedGroup 6 0xb7c5404abf82d2059c55f51ff8a1a34028fec1e7064e475487c818a93730c9c18d89b8a3cf479c4d3831d1465479e193831b136d020e34e868f0d361a1c8f34081810602040f051fb802a005c06351f580b60e428f7c3a3075212441ca51ed8922431a8f3c5390449247648e80fd1271478e2448b0a957718ac55d5153822a177c24582e122a5423607b908c9a67178469951d7864e44b28eac1e7064e0d428e8ccf109853ff616f8ffc9a3b30d468e505389ee13ec2d341e38e7a19dc3d890528283078c0a08350a39f03dc0f6832b0f26050639f87410dd61bcc0a051cb8226178408751c785ba22ba8e1d13305914706089877aa377059c190903ea36f07bc2d051b3840a082416351aba0fa182a364c1e309b61e3c3c686eb0de205063648140a34f11343b78776a32314ac2ac518f8062400439a43458b4a0d128a8c12d22a22fc265dcf6f19763d9a746ce8d08863a128abcf5b1e920f8c705515381f2043a8a8c5c70599453e0208106a28b0d941b0846ea26308241b285c70a05448e025806c8ef712240f780f70ef641ea339c63302da129a306c5bb0ba5182e30686730c15445606381e0a22707a443e505b88ea416c237505da0ba12da888c64f217f42fc0c7464d8f761ec43264d0b8652342a85bc0f70325043e0878608a16b04b4166411b8236117a843c0f701f2269a5d0cba100d9193632686770c1141b6215845ea0cf122c587505b824e10fa360c6d30d8140be84c83a2814b014405291daa04f0c340f04fe580623f92809c37f0b4d3eae7d58e0f1c0e0f5c7044ffd864e342a7fdc17f02ee10fa7f1c0310e6a01448004fdd825a0b2a691cd230dfd3cc601f91b68b0f161c3814ee99ca60a547744da59d1e0a547984d938efe1cf266fc03719be2e326bec03719be000a0d8cd7f052a369a0cac2951b2505160a28d7c8327064c0d88194836700ec1074145852a36920a1c1450366050a7edc16721191b260dc818e82cb05943644b41968e264c2418b4094b32964456841714c93f6645982d5113d22ee45d91a705b60b8444d48bb917622bc16988729f633ec44578a2305b624ea7d8cfb105c20b544a54fb195320b4c4c94ae392be0b84575442f938610bc5714e139daa37e41ec8eda99b3336476a83df1bf1356659384811639350e6a1899309122d1a4b0c96109122b9a6a7c17f062d2426813807291fb013c68047298d6207b4394440f91fa242420788f295b32b6420b8ae49a87122c243898c9a7f17842d04d398912453a699c7bb0c11348607c82a49a3b1a943044d1987ae1e22394d1510e520d4268bc02f1b11345607c81409a1742548098744814b416403640a18c42127a001c0a500060282680c03300da33be813878899d30fb480b4ce79c260f5c7084cdd99ba3b341ed8dee99bb0f8c1eb8df299b30f741f08dee99770f6470d4cb181ca0a1215bc2b706d51ede3db860882df05bc0754197840a065a5aac03116a932b62849112975f16d45d74cab87a6339a64fc485197509f627f827c8faf14343eb4273a2ea09ca2d0c6a50b4132768b691c699170a6c69f4bc98a562f22481d0851205207e01d881e98eb141c68b49e38a1a278a349c5070d251ef626687bc98d314446344b8782522e1a5e3c03f178d0c16192830498db079c85b47458d6e1d12634c03f06d531962848788846f01dc2b0823698c312ac1e54c5d833e0432628c3bb0186101a626c5fb22452f4e295852d0d41168624385a0979315a42898502975714cc1c84b9780b607825c3c221059525b6586848912d92dce5b98e5d0522390a5b9c29d05263ab25aad1ab00d109ce1398bba8fff07b40a047fd8ffa1ffc2814b3d83ce07c40f6885a90a7214c2418858962713342688b3c95fb2bf407e80f712612bf648c80f9133d2bde18d831d1349268e18d831d1345240e7d8898f1f6211fc59e455b84ca0a7a22cc579012212fc25e83ca868b168c28143338d1e102215dc08f09620f2a079c1e9032101f616c82d7131d003629f800d00fa0aec0798bcc857701f48a6853f0576240c39142bb81e62f220d3c51d18a501f6639800d0e460d6405c84d509b214fc0d3850900fa02745a68a6f23520aec1998bcd1882355469e8ca903fa00fc2da834509d21d1c1b583cf07ae0df68118d2c868b156c2af8c8b1a590cce29f807d169a02740d391910a7e01f45a691a9001a1c8c0d38379074a1c8c1a2853f169a142401f837d0e921b0c199847d08b10df626a8b54868b110c61e42bb8e460de429f800d034e01f45a68a6f23522bdc38782bb074a1a5c29f86890c4e14241be8c411aaa00fc1a2903686fb13641be860315fa2c2a1bec4d71986333c22a85ad1601069e03e800d1a0a1c8c29f8b4d185e46a468084550a163414391837909ae14fc5c183a500622bfc244848720b5003629f800d034e0df4688807d14dd241e2de85ce86fb00340d38c2f0e46135426c853f120e02745df8caf06fa33ec64590230ab60f3c8eb4907801a069c617850b0e46345c3d2870915ee00ec40f82271971069e03e851d0a7e027453781a71fb22f620d3c53f013a241c0d34a5b892a174a483c5070e46345c3ce87a50ea21c2463b83fb120e473c5d349078a0e327c8e78c38834f147429f807d013a3f645b0400d801a069c284853f006601f404e8a6f174e47045ec41a78a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x351a211d15f086e14142558422986f0f743aec5ad1a1114168af85bb0d2a45142d185a524da140a211c51d0a2a4bec28283af19f234242d68422875f1d741d78d31186e16b43b3475d9fa21d1c3ae8765258231a46224505a5f6146428e85051a6e343c6a984491fbe304c8c58bd6a5f7146428e92f525f334dc1e88d0ea2bf1a548af90d2a4db49b426692f790ae107c3fb526d8d1e133497b81cf108a0edc9368406a5ef1a542668f95107d4bd61e983dd19f14a7e3438685253d4bce1bf911b0d2a1012978cb1b25bf4b7c48052cfa59e2c52968c4b925a22c52977c1cf03ae0ccc25b515f8d1e0ff48af8472a5db133441f52eb83a20ffc25b50d388e211bc0eb869508150d468698350973f03dc04c8b9ea5d31014203869525cf075c23b52e583a212da971cb3b09a2133448084b9083e2c6a655ccab214943260bf90c895f3134c2668af8a5c318f43208502a5bf107c59d52dd808a3f0296dd1910ab214bc20552d9899e133458252d78d2a0ff423b52d585b61d6c54952d388d20ffc0f040278036009c0834105802e0412968c4d3099a4b3e598841f11f54b3629685f30a054b2e23184ab18c213ec21c4fdf80720ec47ef836aa593010c05a442389a613341e983af08461d943ae52c786fe0e82960c4d3099a0f7496043b189a6133c1d852c5802e3f3a1d7c4d3099e157c1d752c38db21da21d8c07907614b062d68422a57f1d448b852bd85c6043a3b3c4d3099a1d9a03dc71100f608e40b586bc80d34a5c1a981ed00d14aee2da8276a573180c2a652b7805a01b2133c525009e1d1c133870b22514ad62498072a567108420c8a56a56317242e58344a55f0d2c2f886a09967024465952ad80c24ab27d0cfa104494ab629d83908b8717dc23a45bf8b8616fc35052ab8be61a842e184768ecf31a421187670e954aa62dc85b70d414a9e30f9040a54b07c43764cc78c56192a662ccc7198a0782289c5130ab14a8e378873d069917ae2f685eb0a050bbe17790baa54317bc94fc37f1f2a075c20546ed8bbe46922a2c6ed249511b6236805f072501ce2f7847480e30cac2a2400180e60004038529d80864a6e28b8fc08a6f14dc350529997a61562557d169155d4a5e0f88352a52b29ac1a94aaf95960c6c557529382420552373c03b04261b9c07f529183e248fa947c22d02a94a362dd8438a51713dc2ac52898a5e1562943c38d0726016c20452858aea0f12006c00d0025467e0fe804f233e082a716c3611c594a0e35986a915d914d62b98534a4e31444938520d8d5a48328a8c5fb22a149ae0188210a27b143c3a94fdd8bf63f7219cc33922791c7e1a3871e960749ac585847b16054a061f083d31c1138b629985029c3b38b41ee83e107a638727a2cf4524ff0f741f08e069e8b3d341ef8e0e90a71abc26d480387a63d123fec7fd10a6200a3fec7fd1002121442747fd891a12043fe526b890e49aa716ce2d07aa0f7c7bf4e2d9c460f44716527d9ec6433c763452b8a56169a93dc48912bd49e61bf8c4ca4ef11ec4c145358a6a169a93ac50b00a240020a0c0f7028149ce08a845c851301fc14450cf973a433c63452718a1a1424771526f8a16143c2888f88a4db11b425b51ff87ba47fa935c47d15fd49a624f8497024611da933c48912a9499657f847f12cd251616c8944a4c7013c80052619c8604d475d500180624004109501987fa406292fce81026a3d2292ec11f02b924263c48033121103a62e380e8a4b70ff41fb5259807635da92bc50f04254956248901aa4a705540ad8123092d29d616d8a74a4a3383c1ea8f54a49f0b6c8e5524da49a2c8a924c1ed05c6492a4b0c96109164922926c48b12e148fe358923f06a9490e0fa81ed12cd01f603e924305c6252247ec51111f9478e2858cde9a7334e48f18966a4971ad41aa4f318a223cc2924c48712b904fe0f6813ea48f1de422e52458a4a46c28d1c6b10bfe178403e91a2a17f177c22d46518c5a059c85f8650a48701f454b52178a32241a809c533202547568ea87c08ab71c9c2ad51d58e86475234dc69d0d3615cc120921701120782920c4870e5945068a0923f986a182a91ec7db17e1015e02b821e954b0ca45525237a46e21f419288bca4770dfc23b49c586420c8c4e25239864e0c6c43d4f399e6a3d041eb8f38a46f0c7c195887aa46b1424798523388262cc2918c5690b3548be7318f13052a3aca386c173066a0c4a0b2c1650e192a961918aa4a45b1ec43255229a4522352915c0f90899446e248911aa453106c465521da43a2552074c0e9087d44e689c922911ae0b84431522985ba0b7c4395139915e227c171885e9fb344e47ec88d6a27344e416f82d9113544e689c88aea44f108420e8ad0a44b0e2c03151e38916478a504c4831411488e24684851409488600d80250169487e1c18062a43b0b8451b521b8ac21f5a8a9c6ad22a5486621088e8954f0c845534a9b86422a6a90bc08d24092d065a09219242e263290cc48d090a2cea90bc4811305485623183a2a4270f6474252118b7a0a12907d1e714822a9419089c2a41b1abc3588ae4a41700c4800820aa41301740414efd80a2013c77e5207958e2c3c17189689b4b369476f52058ae60902571cae31481452e48c832d12c528968a58a24a4072e1c13e49bb86360c9c19489baa4030b8c16f89329503) (ReplayFast.packedGroup 6 0x1cc421989d509920f3c1db83ef07ea432455c8325218219441828b3b0762112422386051a4e15047ef4433899e13342688b390976346a1b2c02709a213342008b3f099e2ce433d81bd036e10cc28e8b3b096a0d9458d44b5876e12ec1fb89d5012a12d418c8325157211ae0bf90c9087a11aa25ad121209910ce0bc85ff0802009c26884cd167e133c59c867b0b9a16ec25a8b1b076e12ec86489d515720c9459d8433209912d626684d1004e4b7a200c4cf099a134401392e3167105e6013867b037a06dc33a84d1099a10044ea8a5d01fa05e418c91110cda2cfa232c1bd0cea0b3c8fe80cd16c905e62688027099a10044ea8a5d01fa05e44c08b1308ca2fcc25a909701c23e6c4808b7d019a2eda25ac4cf099a134459c8a8f0e1e324c1328ab9095b05fc235c645062511961938adc88671f443a18c6d15b9108e3e8874306a5100626684d1004e133c59c84bb16362cec26884cd06cb107c4804179804e2c4c26784cd09a22ce40bc89d506ca12f459f436589a213340138a5d06ca0ca456e43658c8e134426680271626297407c817913aa133c59c84010baa0d9425d923116362cec2c1842288031344266851d0a32145459d84010847304c0d58cec8803133c26684d1167230dc25d8b1a86cb132c9548b4f03562d420bcc4d1099a05e456e4363865a21520bcc0f7030604c426884cd109e21442678b390cf6132c0de81b70cea05e459f86392562297408482dd169e2fb430986a082f32154196832b147500ae1958854804f00ac0eb802702f2133c2668b45160a05f62f7848f1f2905e6013802b03ae072433f84cf036e19d42668b0506fe05e423c848b21a626241d3916f0a7e0564167836315c105e626684cf0056009c582837f0ed607240bc849121a645bc8ae4179899e06dc26681791526468c57041798bfe18345f84027805605e40be8365004e1004255840486c70d5461a8606804f05e4015817d06ca100420283bf06c617dc2f781dd09964aa426690d3084612443b585cd0a0612f442287f7100220340139221173d108e2668af111c6107c58444018d1a11ac975436583ba075c26586a106ca0d841c483ff06fe133441f92e125f62bc21b2c477096a10120bec02b03ba132c0bc81d7097205f42e884930bde0d9435043af8a2a14742d683af1a1105f60bc83b7080a0dfc01584b9079e077426592a902fa34e42e6849f0a3a146428a8d03075e354a0bec179076e101425c867b037a06dc33a84cd0bde40340be4365895a11ca0bec37f097611920bcc02b03ae19ec0de81b70cea133434a8403080211d423b83650b7605e4247849302fa2bc44b384bb0972271c5868855065a292a0bcc6950056075c2018477086e16ec1b28401018a030c1b48179097231142e680290a3a02c41fb41798d2a00ac0eb840308ee16ec1b284010b461694266817d02f22bc20bec4cd25f64bdc1a24179908a1ee2015c67f0cf606dc33a84cd084611e43ae8433005605e4248848f06fe101c2058363076e0efc1e0884512e22c8c0be85bb0f731dac281417d908a1a541b18bf108ee2a1425881c71f6e0b6c8e5860901da03dc3dc89cd0f6212f4592864f063202b40d74179805610cc266817d02f210220bec433005613340be8af1071712e42e8417d88661a3c211802b02fa118c1fe90c9190a0d8433d81bd036e19d42668493071612e4232cb0d12ce271c5a18aaa8717211495884c882fb13342038179876e2bc2015c4330eba108c015848f0c3a05e42038cff081500ae5ab8433084600ac24f812302f2101c5ae840a82f34bb41e7837108662d5c31c842306c2118c233838b08ca0ff497a84b702fa05e43348cf9005111962048669107900ae266837f080e102c97b8b5d07820d8c1bf849109a2073c232812d24123edc25e802b0cd219b40848d4119f20f746798cd318b62fe48028759185a1c2414e92569a8319b4334851d1f2e174c2de905f240a094a5abc42316ae123c2e84c4589e614042e64b57879e10cc3ae842306e231141df8b570c22187467f883d1a6f14642cd4cff87820efc1b183cf06e2133441f815f161230dc67f4b57879e0dc462284330846127c0918b5716bb12ac96b4b5788660f3c62283c106c6108c265840b08c6119c1c5883d0a32173428092a916ae2d4c22384c914ce2d3a41ec83d16a60f745ae4cff89564b5c7db8cf99a8e343c22383df182601045eb4c4588124bd497d923125f12d0e1928855a23a42aa41ec4cb095e1a823b3c5ad07ba1d9a1b8c51d06e110ce219840706fe4b62219c433099e13341b192d906fe215420583450ed7147428a83a28ebb16941c4840a8867108c33f84cf036e19d426685bb160a11e4248848f06fe26245a28bf116862a4c16d86090f821d0c9258ae08763133c2688cf919fe2ef406d84330ed60ec2211c4cf099a108c69b875d0b7634c4869475d8d2a45142d1905b06fe0ff43ae851d1f82006c716475d899e20f41a285190a2a4bec62283af0eba2c1a69bc423099e13342058d3186fe2c1241ec4cf107931166878d530892110c609906b1a8d108e26584cd084610242058363076e0efc1bf8389188a34c441f85029a634aa42dd85b703b211ca622c4cd0a3a146428a8505188a34242d68b08988b147428c85050a2a0f7457985ad1a9a12ac2218d408a0b343c6a984430956)) (q (ReplayFast.packedGroup 6 0x82c4ef8a1b0dfe1c2c390889b144607c405d859f0d6a015413b800b02d6036410f81c30df2149c3a087d305f24a5a02ac0bb03e2138c31785b3043e1a043cb87d300aa0bea029cc9b185608040ff8b53067e0d2c5fb813301aa45e42698cb7055245844ef8a1b10321bfc35e872100aa014c44d8a2304ee07c42cf86b50c5e16cc3cb86810fa60bee39d871b0df24a5c17d825c89a7326c5fb80d5026630ac1a484d30a0a187c8b686e7030606240c38cd08a0b326c5fb80d5026630ac0ec81cb06960bcc947916d0dce06248208cd089a730ac100834b02620bcc11685ff248a341a268d19f1701132e8e28cd08493143c124913c896b12d47488f87088e3e4225ace8d089211147c1446583da07c443744378ac21632219d0eb17bd10060668cde8763445c3c4438d806e32221c5c45522e10e1635582df0f261cfc326873c86c7146c62c41c187d24b220dec50b0e6a438463541b79a46083a0bcc55b0e65057e0f4872c821f17bc23741078efe1dda039c1e9203901c6297838c805716ec8254027804e134c26884cd1656057c20080730056041c1cd810f12f2048c03884730b6e17bc87f407189a2133426980271656057c0158073070a212c42484cf165e16ec281807125a21732038c4d1099a134c0138b2b02be10040158073070a041c1cc89d1021e25e42678b2f1096212497084cb037a19d430f8b3124aa23ec56b81cb083e3f4c58a85710ad212e41fb8b35012a01c2087c4d3099a27442ab810e820f00ac26884cd09a6009c5958107091e17bc20089d10cf606f40db867502f216ec2e4904b166a295c1b1897882f3134c26680270056134459581070bde01cc1c2840113a2057c4258849099e2cbc33d84cb037a06dc33a850302f225e407b8109169e30340e08b35206215a459885ad1825070642a8319064a2ad411e8cf082f3134c2668027005613445958107091e17bc2678b2f0802412c21b8179075201140864179820e134426684d3004e2cac015848f080227440ad8a5701fa2b5c23288fa820f134426684d3004e2cac015840113a2057c33f81b7038219d45998107039e05e42e9410f89a6133459984d1165619fc0db81c10cea043c16784b5151644cc3ad41798b7a16ec2db8473092225e41d8810e820f134c2668027099e2cbc1c5815f004e134c26784cd165e212c42484d1165601cc015838525c205e425b8107002e440c1e4417982be1832083c4d3099a009c0af84cf165e212c42484d1165601cc015838525c2041c0bc8463075105e601384d3099e133459784d116562124425815f00e600ac1c292e1020e100425b838b099219a426984cd004e2c54015840113a2133c59781790eba2cc2083cfcf020e0ddc25b41078b7612e42e64073804e2374266802709a610044e884d1165619fc0db81c10cea01cc2dd85b717e247b42378a8b12f2123c2824073899a009c269840113a2057c2688b2b086605e4083812300e6174a083c4d3099a13445958c4d1516274433f81b7038219d44bc81070a0b12d4599810f81ee122c0874107899a134c2688b2b189a2a2c4bc84b513a201cc09380f7020e2fb430f83a6820f011408344b585ae2b5a0bcc4d1099a134c595867f036e070433a8479091e1244599897901ee05e2219c4cd004e134c20089d109a22cac33f81b7038219d41d08479091e1244599897901ee043c16782db15163f7411483a28803134c2668027099e2cbc25d92ce87630b3c16d875b15150ebe091836983ee055a0bcd2bd15ad057e0af85150a321474276802709a6133c2668b2f0cf606dc33a8ce906d205e458a84bb0972274459a8ad706564a520bcc5190a3a05e21b4cbd717a22e943b38bbc82bf146428e802709a6133c2668b2f0cf606f40db867525f62c541fb84bb097202544e88b3502be0c6419283691569057e890864e80572be4013c7b902be145428c851d004e00ac94f8401099a2c241d783b70eba2bc21d7c7b902be009c015929f099a2c2428c851d080219ec0de81b70cea4bec3308af1075e2c3425d83f71aa6192c68789c7012a1f3c22486f30319057e013815f0cc21752015c7b90802057c01386870d0619ec0de81b70cea134426684b508660edc25d866108120ec44ea85cd167e07240eb90f10c36056456e802b130110ce2688432896b134426680270a3214740db81bd0cf610043dc84b51636198459f92fb0a0a160c59d44b58cc22cfc25a8b3a8f73009c3b5c6190cc21aea3aecc370a09100626684cf004e1d743b58b05099e13342688b39059e1a1c342837f223610044c480e925a91dae3ae80270cfe133c0db867509a2133459c8b05253e11e430487c10e860d54570475d8eba133c26884cd16711d760138687099e13345a2861925422c120afc4cd02be133c01386850d0e16ec2688b391a621002328c39706e1057e01386830d0e16ec1d883b709a213340af92f08867133497843b1880a4bac204415f804e16ec34386830d0a132c200837f25d6102425883b707620dc4330850109fe13ec27b84cd0ba2057c5848b0d15e2160c28243b18cc21a2c30c83b109911006973840a87630dfc96981f7093d0da61228cf086cb03d44b3430586fe434a0bcc3e107be343a013c02709a213342008b3f099e2ce40bc85ff0cfe19ec0db867506ca15f41b4864b0b6216ec3e687c70f76) (ReplayFast.packedGroup 6 0x7ac9274b9185b646da549c62d03ea2a4a083c11b020e1ed25c0c6c100dd2df60f6924a82831ac41718140823710ac08d474586520b7c3a24b65a45a1e3206dc5b501b52d760e7815896af0bc413a4b538b0612d25a8c44508923d825a7d197252d2d1631586ab0c9d1c4e0ea86a084f317c416340db81b60bdc13c871320892d0e0b9830e96770a5c5ce4a358f263d224ddca3513752cd67c78b351ef60f6c70f4b3587ae2cd259cc0310a1e34ba59ac3e31c512cce1e890ce966308941174b2f8a4619fa133c26718c92cae16f92a4964b19b42ea4b138a1a346257cccef00dd2bc616980578a52015a566c1e90d5211ec83990fd09b52ae6091849108e12ad60fb90ae955333747094a35865608e24ddc239137628d2549c31f2481060600c8017033a0602542c3352139295e18f916294870f8c1ec8d348ad315a42b586a0944f020488a4a198a3209aa2cbc5970b26140a4f0c2c1204d277e843891f01fa24ea4d7c5f113531ae4313498193023b541e88eda93030f741e98ecc92f71d2c41fc7ab0b15209e413883f05ae0b4c52049639da23b742238e429297122459d493588f6342a40cc127103121562dd843e8d0f1a5434386268787030c1e14851a4de49c476a85071da5213e2e485cb0a05212e532841d115921264b1832312a120fe49d82d112bd20f61968aa8904f288c4a582dd14f120761ef803906d5206e1ee83d31ef920662f78472900301e404f47d39c8a0a4c75747c7959e120456647b9807a0daa3c9c3dd1eb51dfe2848525056d0416053810487870f0c204477787d631623b7c6691a6d1d9e20b897a8ebb1f6c3ad4733824617bc24984728e5b17ec85a467f988e319233dc4ab01d119d602791948c9b14ec113875b044918c682c85488c5f15d425783ca8b672c7c121831289cf16fc21f44a1895e4a121dac4b10332130a1abc51d0ba90bbe3a88c7685cb12ac21f4275892a056a134c5f105dd092e18e908a846f48f43ad421b89da13ec2ea41878436338c11b824b1aa230fc0c3803704d2321c03b82750e0e1b841f080a284eb30fc125913d1aa109a610d824319c5092e10d824f19c508de1268bca830f060c1a4821b030e338a10dc21b002208dc603824b031231cc5e5424b84d2092c11b8c070632086c008834918e619a45e58d51006a30fc12990a5163e1c1c69586e118f109a611b8c07052645d4653424b846e301c18c821b00220d240e581d318e62f2c0d78189047326a44dd89c5135d08de61f834906964494653821b0022011428e90a3079e0d0c63983771aa22f2c695850f006e0ed210dc21b1aa2093c61f9175194e00fc288821b1aa2338c12582370522084c37f87210e2201dc17b8239175e41142738d3b1a5609e42dd84ab01a610fa125c269187e45d46538ce30436354428c803f0a222f2c1258c8705ee2ebc69d826b8b761752134c21b0cd2354211bc247190d086e1a4834b043645cc653421b987e086c38886ff0a1a00fc11b8212843730fc10d809506ce04cc0d484a1190e143401f823704261c0c3d5821b012a0d9c0998ba90c8e09a467182f7175e411469d82751a5509a61a4833c846f086c14882e519c5086e2508c870ac214341ab820117960f8c01c8077187e09a40c18bdf0db61b843888707133a08dc10d821284d312846438bcb187e16ac671807700720f8c2b0850d06ae08041a485b30e22267411b821b23e642c210dc1ff04d609a4274821b0d7916ce1a487a723e610da2d5ca4305221c4437f90a48943128401f8c3e8943090c6718349163e34ac1eb850d0b5609145e58c3f076b01e42af8291214a42c437f87071fa21b841da80a309420c948b78baf1a7516ae1218ce306922c7c6958367180e03542d58095026516ae1eb8357040207fc5e580790312028c36d86bd009e2e422cdc00d2551159626b90e68ab713bc2cd455386720c4c31f85d48a4f157c1e9858c8a0b136c22884e38ede1e32269c4eb09ee1752268c4a7094a18c41d940d98a1e0362265c0e917e10cfe19f91c712e90cfe16f82e312690bee0a182f983da4422154c0db257509de4ab8a7305a628e2139c54f0aa6140a138c27317450836103825280070f7c00140cf806e084c5b6809a8007033c001420b9e923d5c2238e6c82d70f841ee8e1e81b300dc655407b89fa13cc2cd406989ea13b42ac40558be20b22008cc2b040207fc5a98349067e0d2c64d801100aa334414889e1143228a440d82a905660ac410b8cb7045a45b45c0889d1466083401881f10176492c2cf912f0d6a1bfc3a0873b03861e5c2b2807a80ab00446158243049a093c63e8bbb1a1a014e4ce87110dfe44f2008cc9b18560d240298bbb006e004414a829117ee2eb46684053848a09342654011993630ac1a4801105ee31f458f8247048a33dc6868bbb0abe0f6c28790a522f242c4383832523250046008834b067e08045a98c2b1936015465b81ff19a2090c126824f18fa2eec686830122f2429481986ff0e0e095c36b80530566085c35e881d045a341c5c088270b56459c0344053985609345dd917904020d2c40c84d080230d2c19f820116a630ac64d8055196e014c0ff801104da09c44ef80d919a2090c126824f18fa2eec68682350a1e429437f84e90a4a08b468340d99936036c67e834b04da286c18f8ff9144e12f48b740558552))) (q (q (ReplayFast.packedGroup 6 0x2f433686708d8b187c87f45498a92461403746bd823e055a340c5150ba91956524847b1495193602f8b968a7307dc83781ae8a63085429c8531001905e60bc900e8c6b031401443738cda16ec7fd905e8087145c02183e907320dca2f5c46f189a17cc142454d846e4ab47ee454b808a45f226ec54d09ba152a017c02f16b514de29985368bd30b7c68e916a86bf0d7c427459786be165a139c35f04e5179e1af92e08bc70d7c966459b86be43ca281c35f0bd514061af90ca89fb0d7c95844f386be4972266c35f21e90d161af834488cb0d7c5e443eb86be299a0cbc35f032d0f0e1af903086c70d7c803434d86be18d2183c35f1f69047e1af811e86070d7c7db402986be00a2180c35f0a050bfe2448d14856b0fac7dd42b187b60f8c77b40c181820fda157c1d30e2509f63558a5684df1aac2f4426d8402166a12bc0610c990836280820c838714040e142558a16207a125c1f508c9070604381c0846b0f9c1b142338d6e4a0a10cc5a30785085e16a8d32841b17d490141fb85c234820e1c5f504f9062e18d89c48233031490f40f383ce475a068c2d70e51030625d83cc817b02f406087f90fe6106c3fb40c1818202f4423841d10ad02f605e820d0ce1030605e82070ce2108420f88450166166412940bf8522392205ec0bd018220e205ec0c1107602f410482070ce2422405f40c1817a0824103867121122f2c06080bf101d030610482070ce2422405e831d179620cc05fc421177902f605e80d1017e20ac21087ea817f034405f8209040e19c484488330412081c338908908421fb205fc655041208140798ee504ca02fc2cf8824817f082410280f31dca0994183830105fe195411a80d1031613341a380bf0182097c08c871d0e36070c15a8680818303443388655017603042cc8217106903061028655060e030474a86710c8e009410382531dea143c0fd858d0f4e1ebc7e8870905122e7477881c11ddd07ee103824b04a502fe104820501e63b94136826f060e0c0417f8655046608d406884cd068e081c35b907f022e1d0439d80bb017e1bcc3cb85e70432094c77a81fb04970f3c91041fb840a3a5428780d103160c1c338864703f63fc43f084f30fc508661028e950ce207ec2cc82511bfa00dc10b87e32331085e20d87f8822f41fc80f825e81e70c1c32a8233046a03440c584cd0ce2191c1a3820903f6095c12a821904963aa43fa86b720fe1cec08b80f302ce0c0c1e785990fc21e5c79285e30a1e3fc208bd07f0e8208247548655042e062c2668671068e07ec0e18113022e0abc78982b10b320944701822d006e3c8c6cf850b0e6a2d5437f841d0fc61af2158c2091d523c94287820704a648846cf83cf16aa108459c424b8caa095412b84cd068e0bfc08c82b0831707d40f4880682331adc359883a81a302f441483070caa08241038671211220c4119880d069a059c3f28655068e07ec41c87f70fe2215c12580bb0e82009c37986e50386062c06881130232045c0178b80869b19c4103809504a6166442280990fed02f605e87f7017a20e4406834d108a107c42b434d841208140f382070ce2422441881670b32094c04a87f709fa1d0494b834d0d620b3c13c885889fb1bcc0c840bd8412081c3389089017a03cc27e880502da12e440544fd8412081c338908902ce05a425c882e81e708241038671211203cc4168167101103ce20e80f302ce1f9a079c209040e19c484487ec817b195407980bb0fde195407980bb0fce195418380f320fe1d04379820504aa3a541048ee5017a02fc05d81b509e613f420d818f052a209227ec65501761fca279c2051d2a082477286710c8e07ec10383cf0b32094c77a80950ac2143c0c587df0b1a035401d87ab0d8903ce33880f30b3213cc41a841d0fdd13ce27e8209040a1cb483a86cd09e60bac55846cd89fa0824102872d20ea106c27982eb168103ce1038253012a03cc39884cd041208143968655068e07a40c886cd0de2044439e82c520fe0bac41b81150ff503ce377873b01e641fc403430797da0c1c41c880d0caa1fdc42b903b203e092a183cbed060e1fd63f7842110750c1e18387318fce108440743078ce2195418e816720fe1cec38b8731060e19e4319825d01761fe43fa841b09721fca5f6c209040e19c484488330fda108441847fd804e070a2dac031236113f6104820505da09e227cc03917bd00162da8005175d13ce10482050e5a140427984fd09f2420c13c87fc97af048c95a42b39c8e0a3c75842b186020ac41598fc497a3121c3ee4bcb901a0c744184bbd8fde1fb418e87e6902f07c492545e9863e4a5a083c5e9020d204e31690d48fd30cac5a246718a0213cc2ea4655902e1fa42108812841b1664059820c8417082c32a8443088a3992105cfe11f9e082a32acf571cd611247a346538caa19c43294b3d8c2218643504a6b8352021c861458589c21612522c5250a16152229ec5ed0a79210e3558a6b069d0c5e121831690830c9452247f183d2079c0f288d28a8b12dc31c84c889e32cf41a6435f86be1fc21b0c1ed0a8a1ffa08dc5e902350d7e1b0835f09e2155c1d147f18fe2210c2108840977703b42264bb78be20b2a5d6c03315f12ea6215845f037240f25d2c0cd23712e462f08b9089ff178416c860889e313fc27885d294af295c8159094973f) (ReplayFast.packedGroup 6 0x2e3a391c5ff23611b4626a8b6e8cab30bc0efc447130901d62da8c73035a01d45c58cfb187214440ef801301721c8c93590cf20021c0420f91b48b6b135426c8b2c80eb31cc0ef8013017216d45b58c2f006601d41e8850906d61d1c3a48fd10d8646841448245183916d60d68b3307eb142c05c81ad09b22e0c155926b0e021b0c60585471a22108420c841f07ea2c522b1c62520d10aae0d68b83185e1c8c80041df845a01c203ac50907a21c8c680400d801a077c1558d051726310401881ad09aa13642b185b5179a033432a8d2d1f960f941e38d5500ea027c5b690a48cab06b406c8d5507de08722dac1df055631cc68245638ac631cc5e6456389aa13641f083d51aaa0ad469642ab972631040d683670a220e841bc875f24c6433c06682ab17990df638086c323b50aae26a84d9079e0f441be41df89b22372006c07103be158c5b581ad0bfe187c009800d017229148d887e70f4a00fc5b3870917062dac0d68c7306862d848528b9a83bf01c40ef82ab0ac706b445781ad09ae1156243847d14b90aae2ab85ff035a004c05c914d0b6a30f422287ce83bf06b426b865481af499423d848912c901c60e681db0da203b40aa8b79184a077c26b81d501ae0aac66287eb229a1a7c4b28cc300e2158a06bc1cd03b61b440768b79184a077c0ea84550fd633143d18cb90fca03b406b80128f4706b41ce842d18e6004c65e8bb30f37033493a4455835a077c0ed81cd03aa1e6c65c84550da61c049358013073a33148a6844519851156018845517fa31523cdc447229a330a368cc2516f200c40ef81db09ae07340ea8bef0da233143cd849b02621e8c65c869f0fe632f45fe81ad0da61c045ce469f835a004c006869f24d51e8e5f78c4f18e602745d9479b8bfe187401881ad0e27004c05c91b08da346a46618c250da2110c65c46d1835a47941a18c731982333c06c8bb28d8b15441804631835a135c49c847b126d035e8a680d7088e2e3a06bc509007a07340ed8155017214fc26b87230c62035c24d85ff20a21e8c36b806f026a111c66140d7888e34f206ac0d501ae1fb41eb8d488d2f136426a82b519f601e41e78ba48d232fec60183d718291a2627b85d28883135c312839d092d10b626b84d91a3e0e5c2758afa835b453434b81ad085a1b4461e442d8d2e1a4433684410f0a4534216851d0baa16f46528445195106b60d686890026142c348866d129a11043c2842d0a3a17542de8ca90c622dd20d6c689035a453434884410f0a253434b800d049e1b14389844917991c4e25a86fb87c63cc2362cb83177e34146888137227a1a7e7ff8454835b1354348866d035a131234bc6910cda2534220842d169a1c4c5f44691888210b43488b7f16d62dd414e85bd16ce03848c58b610d8a0272348c6890d22110421686970d3e02745a68ca319521e6c5e6469fa29a1104216829d19c2339431086fb0a3a111c66a4697a29a11042168c21187a1f3c6208621101644ca348c68900261104216869118421f3c2de80ed178218c42838c4a8d231a24009800d0a161c8c05c86e5088118c600984790e4602e40ed84d7039a2d340ab802f210a18c2344c22d088111560188a50888311542168c8f03b61a5c26a84d90b7a1104006821505961c3c1428023100a309433691d909da147428c83cd1972333c66083d71e61110622a84d509ae10b4647844119861a245f781d503be076c0e687e5088a3312344c51508aa10b464785bd04121a7c34881db0d12075434b894d0e1e1b7c165831522661754298823d06bd10b622a842d05260a44612822d0f9f45345a6809d187a328c5d38c4118e6110c617442d84c6202421688090f9e115414a8c248f9f202414a82630f0a45343e784451879202622a8809129a2fbc9538b4c9013115465a880917ea328c67291a919c202745dc8c7308863352404c455045a32d2403c86105a2218a37dd0410ba616f464a445590120b3c0ed8697001a145422a861d0fca470c4034455859e1a5c0ed845505962024114800c88ab20240068515229a0b3c0ed84d7039a1364403880502b219b440690990df630246028bdd17fe2d9c14684550276203c5f446fb9012003440382cf100a19b40e681db02b214548a684d705360a3c6208c3d0df630843f58455101f241c2ab8964901b2f8414d8c1890130b3c40488050cda203414d828d169a2fa428a91d8901b0b3c404880d100a19b45ee828f184216f434486970ba21a04313480d859e2014336914d208218745a6829b051e30f461085bd0baa202e28e86d090130b3c34b81db042a0b2c403c2cf0e1e25345f28c21051630a2402c805100e2fbc14b8bf4900f0a6c14e8cb4900b30945ee829918511fee29783948ff30b4c53b4317862e0cf2002c2f7000901c626b84d900e11fde22a90048feb03341d847f389ae13641cd80708fdf157c2b08c3923f230723f6c4d709aa32842208d288fd704dc09c8b7884cf004c133800c8fcf00ec8d847e583b6073430e815520d11f8e0fa84810bbe17a23f0cb1508322c8219fc33f15a6255c1708a388fbf11ec244896e8f9f32a414a8c408e47013c02887228f9b121c83d473185c24502394c7cf0e721f343bc8ba88bd717ac09384708e27145430f89068dcb1cd401886ff0e0e1c0438586d70a931b0c63782a70a911b3639682f28ce3)) (q (ReplayFast.packedGroup 6 0xfec8e986f6896712cc262482fa5024942416cce707b63ea2415c52d0bf920a62fc82c8904b17e4862481f924e488c508464382d22a8231fc63f0c8609ca2bdc57b0bc5203e346857b0bf119163228d4e901b076c895480b877610223aec75d1fa920260068392900b076c2e984eb0bf9200629881d48ff346b414243af89220eba3d1cebf0f4639c23fac6b9039910be2178aea8bd740242f547f381d600a23f7ca3f0ff225722fbc56b0c7e0c022b2c5650bee0c02326c64d15cd1fb644f885f05ae226a051c0a3091211fc56e42db94ee0b6c57347eb83de218a3f3d2131d150f5e6ec8de507ae37723f2c1a503f11f3e1e183908bf317e42fa83008f9740843e545758aea033a3e5c41d081d1e8e14a8f1c8f37184c30d80ce8287122c07c81428c47185431180ce8ec729c416a8ac885b70b6c4ae475f83ee06ba3aac149029e032a391c58f1c39065e10a8201032e0b0c17483008a8b15142614713842a0804065830703a91ba60d1819b01951b9e24a85fc8dab403426046d183ee3f2213fc27f06011b2675882931c8d0ade28482b68d83102446e4677809e149455b445b81c200a20dcc78f0f161de43be845b08ba19dc0dc84a68d4311ec3de9101217d09ae28e826a8d3f1a7c42f80fd10b51a7e07b80f910f11a5e34b8df90a0e37da34bc50b0a1e38d2348d1f1050604942d54655916a239c16c88c88c9b0b5453b463185b222ba2dfc5bd04e6485a2dacadb05ae2a322d5cbb7059614b42ac456f860611c2186c03710010c26184830d04a515a60cb828482f705ec2b1c177005110360e490cc877f0efc32092e5081914de24480f905ba1adc19386c889cf41c42b783f680bb017402c80ca89b3105443744d780660f7c3fa44d58c4213ac2e944418046042a093c4732096049c0854431a3360bb43ad4325811a032a0afc62d064a057a216c2f102b50fd61fa842d027604dc71d442d9b0a04e46b643f5a4c236321e2d28b0b990036006864c8787003429b43b3801a2cf21bac00d144d0ba60068568856b003427342ab801a2ad2133c00d13c108760068c9083fb003495541e1801a4a62040c00d0101077e00685be83b7003495441d5801a3e820e6c00d255d06b60068c5c833f00345e94197801a43920aac00d215d03fe006819681e300341e140ef801a3f4a06ac00d033d033e00686a0819700340f040b983ce0c9c95180f28147257423d895a813b13841d9407589122972038c189019d004e29484e8801f1bdc1fd80cb0ea90036006800f035a01c45b080751706433c37d83cf002501d6006800f035a08741f78b9b01b20f945c54071801a16d45c5807118e62e0a038c00d001e06b486783cf07ae004e4758b9a801b003c0d684d500e201d4051800d1a0a433c1e784c311d606a46aa86fb17990036007800d00e201d405180ed01aa004c36880ef013a02e45df83dd17b103be26a807501da035400984c10c8e1b4400780710146136430e90ff09f60f1470e80ee81ab29bc334861d0ba1004e1e7800f001a01c403a80a309aa03542da81a9098a191c077801304ce0fd2077c031035a135c3f9861d093604c48678d1119f633d42af83fb00a21b545fe40d5879e003c006807100ea028c4a680ed035a02e428a861d22660fdc8fc90cf18fe33546888bbf0b56326205cc267013a2efa051c031035a0d0c02291e518e6028c1ba80130d3e02e43b191b0814706b406a407580e2003c0d6807518e608741f783e5014603566aa8d2d01b22f32051c1cd03b600341678155001e06b43f2906900262d342ff80b90fcd01d68a6800d001e06b40e681d509aa01d428890cf079e130426186690cda060c0d785b50d2204d406a86e680eb01c4007800d059e34145fd87e5026a1a7a038c479001a04ec16781db039a0574318400f801a0b3c0ed81cd16d6003c0ae8c41027618c2007cb6b001a0b3c0ed81cd09b2003c076813502aa19542168c7323ca30cc5d391eb1871003e0388bdd001e1874009407196d601c400987f31866014403a8bdd20d2313c0988c2f014614348c68c4a814700cc26a80f1174e06a43689187098a0f3c62586470fde1f5a03ac00d059e0ba2038c00d059e076c26b81cd001e055424d400f96d6003429f80ed013a2e9c63986d1185e0f3c133400d89b201c40068075001e2dac5d380a3185e110421691e5002602746198c3901da25dc07740a3801a01c4310800f001a01c447c81df17b9003e0d6800f01460f7c86740f1819a0f7c3e540a380ea01c4006800f19463512007c5630062003403881ad001e028c0098b4d0172054439190688147189422088f917f5003e03a800d01da01c42b1800f12ee2efc26c84d5056a33ec03c835b006207f421880cd0146004c3f9862519ea41a402881310d2e01ac07886c08147142c155400f835a1d7c0078bbf17b211042168013178649ac8708c74801f06b40078d11088210b4009879b1a49003e1e78031035a135c85287070dd21b843d181830146003c07f8131093617fc31287128f4706b485287010d861e8c22080130172302a3d1c3cf09aa47a40d690a50e061eac2878437216631fc2af91f919f51d7e07681cd03aa135426084c3067606ba2b1c075035a2d842b180ed0ebe2e0c8f28b8b12ee03645cd475f8ebe158e03a8b61001a01c45b3809d02a2158a3afc447229a) (ReplayFast.packedGroup 6 0x3f54481492f925e24fc18f893095972b2c51f45658d1a1a542b24aa781d233c43ed47579e622a9c0668db881b73b747518ed701b63ab202bc75700ad2b0e5618af915e92b0e14e8ac295f30a547988f1e95eb38f47988e7295870a447988e5a93a3274c442841913a1291e34686950d321592463c84b15ed22265b98f631e623b1a241c42108f6122443540759296120c03a84211271212e8c4884a86eb231c18e88888337068c0cd837492eb25d42c44a1d943a14e225bc5e7096d2886019804f15f10f4e1ee83d31ebd23865618af505be291a45fcb0b05be2b12326c64d115e28fc16c8a2082f322d447088bf02f2228256fc6af0c092a5e044875495232a441688ade8c9b193416882df152d018e08f80628bf317e485d4ba585b2287a50ec0ad014e047c83147638ec628724a4cad3129228e2192c089064928764578a1d05b228da057c0af0152047a403c8070fd929c62f68ba4928745dc4a1895505a629c25b2ccb31f551aa63548b650fb92f0e25684c0825704ac5e14ac983e61f724b5cac9240225ac4574bc3818a489247cc9cb11f12b2690e8ac892eb3f9c1b5483983ae20e24a3c9751786251c4ae4bc385c20b74573498f966e33c49424975915e28fc1718938928f0b7c4c7458586d6161415b490b806600fc6c2490585a2251a480d24d0912121c4ba45018d7e453a21cc0ad014e14020efc1df08711916482890108fa242a263c645098d2416243847b1209115622a88ae900722bc243848b1271161e2c3820e84ff09fc4018f4c977f3d247988eba83fb3cd47988eb28057048c2b281fd0d2a00ac7164bbd808a06b25dcc66d0991202629788089767033c0cf85a6975316b426e4ba7833e0c025d2c5ef07252e7696e83f68bfb033c1e185fc973717e41634b978a1214347ae45778ae615dc0774b93808a4a6a340c6170c1e03c40ed8680971f039c18a4b8b99e240525c1c285201220625c0c34508092dfe6fc81891c8d2de6925835516eb48345a34acb94620c7c53449cb93962b2c19689bc96df3de422b8ef896db0cf45b5cae90989272e194832713952ba6322824309590c8e551832315d12abe8b48aaf149d2d9e7ba85ad1ee52d8672a82951dd52d6e20f9232930f11ec2448986967f2cfc23f89908b2b1d4422b45918b2216525aacf291f023dec06d8f0c8fbf1f7c58d847f12e12d3e5468ec8969b38f42248ec0968305a425241c7839e071a0cec1a5033a032a3b3c4d908421d9a59ec5ef021e26a41354b2d853a2e72407c695101d132e265849a92ef0f3c79840e581ca25da595c0d502151a2e34c868b0c4d1f9e7378ebd052a3c6a1ebc3d70fce0f6c1f18e7e890722ac42f8483114d2c5e28590e3041d171e2e38bf085cb318427d82e494b30d7c2624a458baa15d682981da8ae315c42ba47e1948a1f8221dc4ab0875291681088f3082e2c5a452ca592566229420a88aa8a3f147c5224b23843634da434c2e3238d136643884d910d101d623f80748d37101c20281c903ae1a6a58ac41914012bee4338973084225c257bca55114610845294adb89d645620fed0a703f92ade5d883e3199921866fd83e11dd516562ca886089cf13d427684fb09cd19ee3ad867b17e1252e4a592771319252e23f894a8fc31f844784ab582e60232555ccb3095a2c7a553c50b1af9218635c886093b3072c0d749d393a6221c20b89d895430d14205455b89f6156a546ca8d053a0a4472f4a8d9e460a5473d4a819d5638fc1498ec0838f071c0d74071853a01c2539c47d1655193e196864e94df1aa432742ff83de0bfa535c1c920711bb60f686ec82870b840a144ff8d6213fa185c5c50615299e0f487dc877f168c1df47cd8d5e1f3252bc3ed14d5294625583e509da0f2c01184ef087d14c610a8530949307945a743b180660ec22a9c1730aa51bb623e86ec8283122c0a042678696099a001c5090005133610484cc944f382c1ea8f508e470f3c391416b82d63e1c1ef8e3284ff0f741e88f5482ef05dc13f49dd9c9e0a5477347c78f8e2b4a418c83107ed03ae2de80ea938b27144ee8329065626924f0c2c923660c1a414c0bd07d61d7a162c829040a0b124eeca3f065a27024e2c9dd15d20c9c53445c78b8e3fec3ed49b9a0c212da280d1b30a0125ae16e896a8ec71d8c1688a8092930b7c16a8a7285b72c8c52982df159d01f603e82da8fdf1fbc4dc893905a225224dcc2d705ba28824a1d17705a20b744a149859e820f7479a427f817a09fc18a497781ce032a4b7cf49201639b24b2c96512de28fc1908aa292df2bdc1938a3092cb270457b89b486a32c345628aab248618b41a8495b96e639e476382951e410d46355835092af1a943034841954e22ba13fc23d04fe0c4a41ec8411451062e0c5883c929b26e456f482b89f615dc41580ce811b023412048f9934228dc1958a4e91d717bc4d445658aca033a1c2c329070903ae2dd80ea90c3140c32b80ce86170c2c14143c7811e0f1a42cc1e706a9215e35791ab0f99213e0ed90fe800700e4001434f8d620d3a2bdc68d0af5211e1b683a2908b370c1548da08a63080429844af895e130241dc62d108520e60e78093060d0c4618a81770ad20c42138c2710265170e1d183c323dd07f60fe85c3060120de02081ac906b0f4c715483389d613dc2e6483189620f322b3c56700fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bbe234805e91b72bcc46d841915dd0f661ec8efa97df13ac27787f897db363c09b8e44825f14cc80c405f80be04ba33bc5ad0ced2fa624d9215093d2f266af83e11b4d2f0e30e8b049523193422a848715212f0619c8bc2976b3b7c2d68ee0905b20b414b8faa96e726a42ea4b4f91f2417c18e49bd87860e4a18ec31d0c3f26f4193861e960b344c87f46678cce1aea05cc0b916090abe3308659055d2b6650d838e957b147496e45f7817a17da2b4c56905092aee10a8201252641bc0ea4a9f9fba09a424b468989d61a222e3c5c70eb52a6e520907514c92a66523847694eb16f407349bd953626f250cd0590001282616882df153110be83a842e93ab2904318c631144515a682985688fa72a343e98b4e878f12c41e3482d905a32ea072c1d303a2039490849bf99d608ba002c56100091fae12587ea9373092c4dc81eb11a526e612587eb12b926de74983e31bc5263e72a83e31ba517ae62685ea92570334212488986fe2e0220ac41515b2108444447eb83e61faa2b4c92b0ad1251644f85431155248e4a28958898f131c19e482b849e000a298c5310449204e1cb84068fe7008c0bb82408edb12542e846cb88863902325c6a50c951aa62cd87f28d1718b455d45e79066319c25b4563861e2ed42b145918eb6209424d457d820203fa082c1051fed000e001847d82f20fbe1f7826c85ff024c23842f7890e11f44ea42c9937e0c8454f426d8cd22c8a001c26d07de1b2c00186710aae1a2c3438591164509b613682c90b321742164c26d0d9509f65608489047109b62ab80030751072e68d8d370c32184417441b582121f64862808280070944338918d091e186430886690a321ddc0e583ef0006131428c86690aae2f042698c830b7a12dc0e781b480074634247867104a2186430881cb07de155c1238bc10b7a000c0e381b580aa28ba001c671091e186430881cb178211e424a86690a321ddc1e783ef0976060c2ab80ed0332068411785bd0afa411c13e84d3042a32745ad81d504da0fe4164859d022206d40018ac1046608e417b81ef09b61e3c3c686eb0f620bfc16e88d1198e23620dacf31036a0c8c78f828d1e6906d611984510a0a1db40da81ef04961c5c12f892284fb204c13e842103e629b455e86a884fb227c458827d1139072e33485190eee1dbc26484c115b605d42ad864105d241742f381cb228d204e455893903d629a451f8a311582204a17bcb7317921c5417b8de9019a360a2dac9b70b691bb62c7898e82e30b8c37640c5818a441a054c0a902e1116e104845a8d2316f434845e78bce26e2402c685100915ee34a857a8e2715cc41545bf841216fa102c2050e25065e1048196800b0a440024857890e215a4e9ca1911fd2746117919b074d202e4da880a936f0b8c53a49b58706282243dc87b136e10844da4093839e075c049488393a627442108882971f0a145c7828297cb02c402340e7850a0a0c073905496c7089c39645d789ca175c09082aa96b708a481740ff842a080407f4b558c6a103a523c685148d2a4623d8a90825308840948118969b0cfc4a3841d22712c9e9139228963307cc8894af784520ea22fbc5f706292b5e1bf840e95870a140bb8282949f08a47ee4a3d8aa228ee111822e946f2904171893a945f0e8c8cd822e9457404c23745a583ba1a742044381870216942024a29966e474250dc409080e16941c948f5963223d420c8b2693470f542b34911945e268c51d4107945228f450d81071475049e2f9812686eb0dd446b40e381c615ba3abc757083610744884a098c6a102a495c3490501202e01486351015105620a88d4924b3a0c14a8f2a884b000496184248bc7178c863481f903e2824492892a9413207c9118a089433121c24584d88d372c7c34d4415882a234a02dc05b018d197e32b865f03c126ee6ac8b2080c7018c014491f8842247a4d8c421132925e64d288790842269a4b6cbe112a73e8c20f841b11c52496240848d12491826357860891f700cc01e8d6c905305d441484c8919b029c05680288fc315d42e9431d945628dc18e89a08f9733ac7ea919a881f1f843e5840e8d9b1b3424d484992ca483c20d8350907b07440e481ae8473212418d832912a5062e41e82391376062a20ac4150842233241ec9bb107a08e2444c41915ad136626c897908322632207cb5b11f61044207483b87fa0e8a3e8cae5083e234a3abc90d083e2d222d3c5a7019d18d606186348c3f0c6c4d8435195ee259490784212472232a0bcc251231a19a459183cf0c42187c28c8247049e15f43bb8a1916c616e482385bd059e0ea441d8aaf02f22b0c5a6888882f30ea455782cf01da0bb4178810906a2060c642875702f225b432987d10e861084808927a90772abc51b8a2b1076293a3abcf731c2e1d5c76340dba4fa036c8678b5497c33e945794bdd831239125ecca4708e52f4e1838b4294972934450842114952f360d081990195110600b844097971cb45538bf08b4f14c42d34bc99bce03346c04b739b1603346f9409381260c0a585c31f10852be60668b68836f14940db48e991d22c342108b108b8b08b41d44307a24a175c2e28b368007361c7608ec91bda2b2c00142cd860e0b320efc46303bd2bd61bf83a2959703346f64ac195960c8e191832906362b0249fc12308e6159634285649263) (ReplayFast.packedGroup 6 0x1bb68758fea8d9701440188a97041e1f240de837d03d61bfc3568c9f257d092628585ad07c23e7c124421f8062335c38086c30a161494828821f0916336a10fc525009e00c466b86ff0e16087c38086c30e0e1b5c285905100da213466d86ad173d1a2e1f08d5a86f708e4497409d9fa21d4402883fb013a0dea181c3031531080e1018d4a8cdf0ea456c45498e8e1d3c3a4870b0db21522082cc7304a2004404a8c271e62144410081050262336c1ee8b98820b0f3c082465f8a32197a2b4cdf71c0a38645d78e2e89e741243af43eb8d96258a1edc68b10850aae19a8176815f07dc15580af05e205640fb8671066a2a1483b80ad023d0aae17882aa860f0f6c7f68079182d0aae15580af1f5a0cd45e942ab83ee02bc081823b02ab19c427940af82e60d243388493015e055408081030eaa18d40d58bc10dda10f486484c10d7243bc103805904d215a20aac1f70ce20cd45429077015a047c1558621081902be0fb8671060e0fac0aa80af15090fae1838335224d0c1e24a8173069207dc338814902a2040408187550c6a06a41838207064a016411e824701822e4c1174307835212540b983490eaa19c419a81f716860c1c134805d07d6022c55e866f07ed1e6614890ce8e5b16b475e4615806e147a0bdc17b20a9127630a849c837311ec21581b9212915962b2846e859720e440782ca8dcb095c675425584aa04d4372472b8a2a46fa372cfff000119de292850b009e1b92322c3df019a23f22c6c051256d0df6285837d0e69161617a872a8a6b142c0288a9688b3033481a82fba35e4ada160c02d0a0e033433b42778a1a0f744ba420b87d23f0a0e9c5070a8e43447f5419b8fb61cb20c8c08d014e066c0e9927f033606440538003011a0f3c13f84bd0cb2405481191050b460ecc5f9801083a7066c053800303a602347a241d38006029c19d8f4103363afc0d4884b053a39c20cdc0a7000602340cd8f4d03a61d3c6348ebe83a71c2426f8ebe8337029c0cd81d3011a381c03e8f4b0a0e191c10587030f5616b42c5420b811a1d4c75a41d380fa029c046819b1e960cec79a80b30b5a2954568831b03a62aca0cdc0a7032201f40018b970336082c05984790c8e16b45908ad112e6161435b803d00660bea105c19b014e01f40018b9706763cfc0d48e6f0f721d3c3848b2d1d79066e053807d00062e5c32381830416383401c819b1ea62fec22c8f048417000c19d8253014e01f40018b970c8e060c13b858d0f5a1d34632820b03363582105c0a7000601f45cb8647041509de053807d00062e5c323855f0417116470485ad12f620720c8c0a7000602341058f5b1e9214340c88003014e082c0468a35011a029c1058f4900063d6c286807d1eb2091475d8f03007e158464b4191a2ae0644705420b80fa082c47582770166029c001808d097a2404882901504fd082e13b80ad0166029c04684bd03524a341054277814e000c046807d097e09dc4d485ef1e8a1f7a13bc4bf014e000c0468f4512010646323818303363d4422c81911e05066e03c89e321d6437a053c0a7104e1fbc25f819b04ee2fd421088668337029c413841b0fdd029e1a58003011a0cec32280a7093e126c3ad812d0bf62e1c25f84bd067e132c1bf819b0e46094a053c65900fa1ae42f885c90b96000c1a5833b017a033c1a2822f0a6a43bc053805523e2007c0cd8252814f0b0412980ad014e2782322c07d135e023403e83a912d518ce71d8eb5088e3ae22d2c3a912d90236046882b13b10236046851d180d074e12290ee811b074c28e833b017a12fc41e8fcf04a6005c22c808d0a3a10241a292050b7a0ce20e9c4bf2145023625f840e80fb0cec001807d04a630342ab8515097e12f42e991050b7a0ce465990d9097e30342ab85150ba616f419c866100fa0cec05e8551069a000c7de85570a2a174c2db91050aa2094c118822d045229ec04687f3058e074c0d0810b24aa18cc3aa85a5081d18ce31984550c8a1e644168aa88f331f1c4dd84210c9a44bc4fd4633966a2efc302c64d1fb2252421084cf941229520e9c5d30b6e16ec0e381d30a721f8449e923b1f56126c4818bbe8873155c88241a3964e2b3a0b7c10102dd01f605380ad067602f40d481a300fa047c947407d848a43bc114822d097a02cc60685570a7e133c2ec8439226e181412587990c6625c403e848b247d18ce21086328f33350c7d8923e8c6722ec243923e8c0b18142f088b314ee108453c44cf97c62584267860591ae2bac2108ae6899f48343ea860513e62b845518ae50f760d1c2cf84cf0c661e625f1c24b226e1f544b8848b17c525c64b8886f083e2632609c24b06a91f563f587d4981b12fc4b64c09816625b2001c5990676000c4b649d98b3242e20e9c1d313b12e9e330865903b62e9a603c0b3015a3f3a303c6b10c0d301612291548b0f143c2c34c03913e03e443144f98c6a1d520c8c19109f12ffe310913297f72f7c0c8d0eb086d03260dd80c903211b2e5fd84490d952fee76784451c7d2fe60b4905697ef08c410a825897c70b8c8d24bb39612150c56342c7a3660b1c2de8300926f15c45d94905920a24da5e2cacf12e20b745294a4394862f8c5e24bf585ae0b7450f4bf387ba33321e2c515078926fe8c089be95e746ac3ee4a978062332a103c1030202081c014859b152d)) (q (ReplayFast.packedGroup 6 0x196e63b8051174118de31b865b21d11f3e00a8a1a8f8b03d402143c783a20f1c15d84fb15411e966fb8bdd1d9100460088b2a8cbf004432f432580220c923cdc011174d159600885648eeb004449b4759802226f2103c011040d1d560088bbc8e27004441b41cb8022072a2d3c0110b4d077e00881de8deb00445e646e9802224fa36ec0110dd100ae008802a8bfb00442fe468180221a0236cc011101115de0088576833b00440ce4571802215c22bac0110ae91b4e00887128b8700442e146d180222032367c0110ea91b1e00887ce8d830044400469d80221e6a311c0110c451a6600886d080bb004402e400d802200321e1c01107850ece00883b285d3004417442b580220ad210ec0110439078600881e08103004404041db8022076a0eac01103a906b600881ac8cff00447e4419f8022067a078c01101e103be00880ee81ab004406a40cf8022033a065c011019519d679a8f3d08863cea32ac28d0536397a304c29b1d05039e07390888b6b005c7e644f980220404081819909f106de28581b68b2b07940f388ca8b1b006413d89e08b0b004452243e38c8e1612198c29d00760cc21c6d19b1faa4262037c2911fdd010e2c68e7b0452163473d84df1ce60e341f18e7d1c7a143c7268d750062013c03780431cea091472c8561041e1f242a3c5950dfe2ce43a8841308ad01be726858d1cf6137c7398d75009e38f401883e31cfa143c73b85b5073239d437b87590d9e1b64384806f0a8e084a2dac58d1cf6137c739929d071b375c6ba8e3d07c639f489e87070dc20f8c73e8e3d1fea0024287838c8b1b35d471e83e31cfa16343a78dd68b1b137c6398e7289bf35d426f8e3c8ac700444274547845a08a47318af11c99137e1f18e7d0a1a137c383874d0f120f8c1ee8e7c890b145c7e74459a2e22ff42428c6a87c70f8c1288dd687c70fbc73983df07c50f9e4ec823487c73cc471e434b852e0a2c14c8e3886933d8c7ba86fb1d8d0be65c5825284e302f412280b10ac5080e37a8774840343b41d141dd802219a40e541d980f2157c7f441d384a64414120406d85f21ffa008c01100da1a740ee81d307ca1b020e9c06d12d9061e2da892312f901b60368c73002101b6415806d03a608045ea8187179e149460587a50e121cd45d1418780da00441ce822d176245fc101406d83a60804027802d1056061c11680cd00da1b6436987a50e0207646ab913d18850766100804f0a4a463c6058c48830f00440ec86990d8e0e641ce855708ea061c8bf890283a70044100834904e20e645ca8b5f0a4a20ac5cc83e10a0e16b42a381d30f422dc43d58b1f0d262e22138cb5f069209c458f824704022e145c4800f173109c65c28b7103ba1a7420580110402268c5c48271073a2e541a58b9907c247721a5c0110a360f9c9628cbe84e3076434c818708ea0e9c116855704e2240a172c04f08b109c63e2801082f30f9417241338bc21822082c3211179004609981790022093c5cc401182662da408286fb002104ce0828011026645b40bc82710dba0804292804f0696093c2c68c4907c619fc8c28bac84e319541004179802204cc138883902f209446118cc9176200fc66b87070e9a19d241cc2cf0dbb04cc36346758a122072138c13304e22e540088201020a19563228c4284e304cc1008215045e004408280950692094c58f8a430a1208041a5827105e63cc40988a2116d109c60088c81040214942ff8cac820b041413841338dba08040998b69009e08b4611867500220d2c57c91ff0caa20ac62446dd826608b4611834b0aae250c116861d22fd19d66138133907209c41168675002214440998b7b16ee2cec383874d103a0042101c34b127a155c4a14133802204cc10188390df609c233ac0110b1b19141004203802220e4099824f04022f543228b98826704cc008883917460f7c57c8243007208041a48b691836013c03b8b8d045a1b7c36d86dd1846307c36982030cea163461d8187186204d62dd91828267214c099822d002208045ed8b691846013c09a824f189214341f18bac90a7093c0088133107208b4798851104022adc1f18b991822013c6454839812a0416082813288c7118c8e646e38d6a21621acc46306b110ee240885286b310ec01192ca80d7033401686d90dc631ec035401386b2004a41ac59f04bd206e15282a3059e44622b4c3e1000b37dc40283cf000a38bc172ca511f9e005c00c82e4800b206c6f18805079e00142228e30800b35a428e84290076143c3288e2500a2322c70687850c4238648998e050ad2001417a8b1f1c01206e1e790a2800b143c0024805903631cc1f0883486bb1a54402417b817a05ea101c35d040514ae2b9852a8ceb00cc33a4021804220e20b7c59904d9047608e816e814f0b3c05340e5838a0392433c7eb137121360fa8b18908740445bc46818a2a1a02348c5150d2120f6286897486230d2418848058d32201241cc015136920b631584a280af015c22b480f9bd63cc470347f385a222d20f7c1ef09121f723f0c0451f711b162aa86c48fbf0b3417947db852e433a26ac4f709a91f564b38865084225a23e3cac508422b1a3dcc7b90d6a1aac59447b995a21a9c56a47ad87ee25b2267c4cf15a10ec628483b08b2b00c41078c710dfe10642ca474f8e6a092638086c304910ec668080090761) (ReplayFast.packedGroup 6 0x6423184950082006c00b8015213e132c27e835f0d1e196436a90dc86bf11d4646857306bd13f6317812f08e9092e30c816a83cf079c0fa81f10496040c44244a192da2c9c24a88d315ca107c5e2416b859e228c02288810082006c00b80150942086c2698b231c3a05ac63084fd045e08943e584c90cf6040c06b44fd802e086c0208045164638741e48c6102d6134c440801b0d0213241fe810321a6035a250c8810d7214e426186390fea153c340860f00f613f425047f5845e1a4c34387f50449228e0228be11103155c1d443e397be0f8c21b47b78aa604223c9ca531472228c51686b702ce2922078c4030ce2076c07885d48197051c0a680ca807300e45e38d89005a37ba3bac665209d1d9e1fb859909891cae18990e88c6f18dc03a46a5821214e410d469389d613dc2f68b728ccb153c34045238a4632b232dc29d052a36a42a38d9c811f456c04780ca8c8b045421591a708b9176e08a836089433874250877489d31874850435b8bb613a20ecc35b03b118a624f807688471aac2118b448c1b1474306455b87722e02147c043245e0a6c1478ea88a8f16f459241d9805a141c0ec452d8c3a0e74395852f0a5a49a226bd13f161d0f9e24f8d3900ed0c360848afd032d0bee42687f11381082e247837f167a0e9203bc0771b6501ee03d8d130b92156a03bc20b00ee3d6417d929d04160c341288f5a861b3d241ee8bbe85f70bec1f3830d1e910f9e17d8f5b04160914781856100ee3d6475d850f00620e641148f4f1dfa083c3e485471dd90c363c98bbe85f70944105c2fb10560bec03b8f591d76382c1148eed041619141f38f4885f73aec705871f1eb5082e7058ebb019a013c7a88a2705f60c3203bc0771eb614fc10583a91fc23aec3a787351c161c0c3d586930cb5082e03b8f5b1fc23aec018874f0e6a382c38387030e9a1eac81b86931e92082c7a840779fe620ac7f080cd048e093c75d8f031e7a142c8f184d700ee01c41e7896e8bb7176c31486a50cae1eda32dcf971ea113663b384d88a370edc9794511807e23ea01ec03d0076345a219c93d05e6065a208c1090085100635886ab16950926124913c85770fdc70e863e846b10cc7f541978a22399428e81971baa14447328c530a2239940cb83f11ba9065e6b981971ce21c7c71d41978a2239940cb8e6f019a38ec415822913b2392c11a804f1cd24adc1ea91af0619065e06688811ce2065c41588e4832f14fc11785111cca2204738851b019a00b420083cf07aa1044734865b0ada1ddc733824f05760234332882b0a76466c0978e63032e2d3a200ce3b0a1622047388401048e395a440c74f1c7514462888e711ae6091c1288e571baa135c71d451187ba3cc471d44d780ee144426b46e789221b9a42cd13105891e5e06688f2871721641c545d7890e2bca2b8c60f0ae202d201cc039006600fc6ae45318a62175c48d475f87361caa38fc0cd0a1e1d4c3e4870700123f1a37cc11520d91b7632c8661019d18fe4e688810842273a311c63f209d07160e28b5c8477011c11d81088baf03dc07e89328a0314048328dc308923732298c0f701f22682280cd771af6110c6bc44cb9056094a259d0a3008a16f43b084bf06ad0abe15784b288eb07343118531045d116e20581d708e9020602080810a0110fe0189258870f02b402343738082038407f88f681d303a41b9417b8cda005c00e8023064a05ec8f8427b804609ec12040898ba617c4176808916e50a0e2e5849e84771b3c023420988ce17f2092c8a511fe0b7c20a40898aae43fa014c33b0112064432c8028818f11e4498402981121be428e80290a7216f414182bf050e049401184bd09da12fc33080cf018e1b7487440c7803e008c0638403099605ce1d0896c811316f401482830dbe0bac38f4029a1de05cc044802905d61c3c3af4029a1de082411d80288413022429c86f90a3a14541048867070e2b744ae8ae515ce454c51f4387897e2c9a104c5391206126c43382cf10861cfc3dd8209226e0ea4906914915fd082635b913707524524580842111bd00a6014853901120bcc13d85bd097a10fa014c0890a720bcc15e827b04123f545f8849f06fe0e1c01491fb0dea43bc37c851d048a011a044c17321de1be428a81910b7a1d7c2eb81030112116c02c822e8ebf09143af46f9a26614e6001833b0a7119ae7de8019239918de05187ef05ba11ec48245398a7212fc31d80bd0cd614e405781908a731be43cb86370a72064231bc7970df202f42e5819104a607dc08186370c22140c11f81548c6f1be40c881f70f2e094c03e86b90b92172c5b98149064a481431b80ce8f2f06a437c871f817a28740c846f9817a12fc32c866b8d3a13f42074027804e1c7a32fc0270df1195e01387968a93116c4f04525809e14942a445138c6a2372232caaf168623e205ac51503b60c0203dc07b0cd6144c05e846480f701ec56d80b48a27197c32b80ee816b119428a8513016a0c0245ec699020618d245ac75908ce033a2b5c565021e400a05ac56b01dd020605a8147029a020242cc7510f3a31aa429c0390a1a3002427c82b047a094a41ccdb707c2358241bcdeb07c23afa406cdab1e6236120d7c243048a2ad40d746bd83ee19c483b86bc90130bc42e8410590fa041444f480184e6413a3ffc1f720351b8e41a901f0dc5))) (q (q (ReplayFast.packedGroup 6 0x14a62a5805d0fc1135e32385d088c70cb43e244618a2e0e64944437b82121a7c0cb42e985e2124c5eb87330a7223ac2dd85cb0cca0d145d587d902b509462f2852908c1077602e83ae821f135c47340bd879e077203dc24f00f502d602e842c812701740ad407b905619141e286170c3a153c30782e9045a145405e858504e6091c82382510b7602d42df807b0c9a043c3998bd9025e4bbc049837b157a118c0c5828f14950dee3b38047013219d403b837b09122b02326c82b0c8a0f1430b861d0a9e183c174822d0a2a02f42c28273048e411c11482c70b7616fc03d83cf22f61934080894308ca07f2326c18b0cea19ec3bb864c8cf746043ec815b128519364a18a6b080d19162cc807a801b003420183948c832c744768421163518f619584228c731d8402e91de8b2b05d42ca84c08c63182c83e87bc86d301741b4462587be2d620c3c8bb1f6210640c342f785ee276c23d89d68afb18f432088008a9b240c03b4005800a38d2289c56314b513e63168b0a895308b452743d387a63dbc1e88f66890331b46c984a88877017450e420384060632103c05d16ad075611586250fbd066655281d481c7008c07141579eca3bbc33b8db882ab12048a4907d0875040602e81f702ae1af405681c680bb01741788101020712fc2e841018206040402e81470dea19c45aa405d83ee055402e82070d2602bc36f9097033208ba103c05d092a19c427c88dc83ab290418f8a328333410c0ea405d8ba201740aa822e80bb06647d6805d0202040c3388a9f092e08842cd8207117a43bc2a641998202040c33885130afa125c0cc8631117a2372318c4970ce2166c09588dc8333125c0cc919b029207dc33881d509d613d427b8a99097a41aa2bec51303ee406c581876300ed144e0aa8513045e01762be81f70676132c103805d220a2ad2289c155011a0ea20aac07d02aa0f062ab85d08777057403b41eb87760fda0aec1eb1fb1055608081030ce2144c03e815d020607dc36780cb0cfe055436c88dd18a2101c1e084c086930d2470b415d839e07dc1168bc302b918be1ee877e8ac713bc2b146198d4a44122fcc47f0df1004e0ff80128beb14bc3af4003800600a221fc03f087d1636011858c8043007c01045e78aea0c020dac695036914262848c968b4f0c645a74595988a179a2b9c695145514f628a879a83cb00cc13b40c983ca03221c7c53d09260e3a2b1c4fb0b7a209226fc72d1d7d133e35b907b0f2a1d0c609420384061132250c137032d092e851896d0496125457d88c701f2065c4b6824b092a2bec46382dd0941092e851815b15f6092c851815b099e137c4638bc509fb0b7459344dfa14601dc0cb8137088a36c2267c26b11d619aa231d29d038d117628e8bfe880301dc224819686bf0a6c14b84de84171fcc46441eb8c9a108413341e7892a220204cc099059e011402080ed0206079c0f5840108ba02ec2108463099e292c45289390aae220410583a308f2297425d909f06f20454530835f0856491c38c44cf90ce029c16e84cf1322420439e84bb0f622d144c44463882a2b144ae85571102082c1d1847915ba12ec1bc864515c1117605382cf08ba118c46988d910c6105424481ef11921e3c2ab820b0ee2233c25d922b0856234222ec8b110be292c45288ab091207bc2ab820b07461e3c45384bb06f21de408a845d085622a2231c2dd10ea21bc194907510ca11e4440440189fa118c200888e88c7108423189f289fb222c21089e689cb10644bf44cf93220ca449c4463924e0b744f3440185ba21720f5c0a7059e07ac57689f511aa02ec4af8ae503de1e2c5638717213e0d7a0f5c0a7059e07ac16e8a6d13d222b405d8a65121e07bc18c878b0e2e292c1afc55709962fdc11741eb90e2265449d81eb0d560ca494b87410f2226343ee847911021f520f3c10303ce0b66571886912760b7c4c941e7820605ae89c8421128d0266167816b013208a40f38103227224f419f8fdd083e2b8c434893b132629cc4c141eb83e207ac4af41e783ce026411482cf02120b6485d90830bea139216cc16b1fb20b641af826784ce10021afc35f05be0b4420f8a8685b33f6445789d505b20d7e20f894885b30b6420f8a1e83cf079c19b84c883cf04240f38099045205ac167835f21761a1434a856286bf3f641af841f080329e452082d515d50d7e20f8267941218c20f3c099045205ac1678041003618fc08484010b2a2384265884f0aaa08c42fc8949099e3f6435a903b0e2e1cec1a98327174a22ba04cc26702d60cfc13381e706be0b3c117816b00820064081812108c63f5c264816f04a6026411e8ae90586198480685a712da2ba41618045223620ec235409982060d4404c44638206130a200c9ff13e20b7c4f24267859e0d7c0f38401045e0114020896d1056132c39183a9074638740a783ff1556099c58f440182d62d3216dc353210210020f3c1e7213e040c26441e7863205ac19b833b013303b416d846301da1f440f384750e821bcc27e8193211e026446144fd93b60b7c4d2447586a642045ba4463964e11d446342db8c7e0b6c231879308eb0b7c89d446395a63f6c54e435f859e01141af416b808a0b3c0b5824b06bf28bc4b6424b8aae25b20b5c16b059e092c11485571fba09a424c424b92da0b3c0b585f1045e088c12580450746) (ReplayFast.packedGroup 6 0x17405340f58a0e3e7c2c340eb80c20e9a058c34f0e7e1eec27f408985663afa043c29b051a3982042d1db014a1e7420982ee80f7160c4c6841d10e101a6034899f12260b5c4cd406980d22464168891480d30b7416989ac804b0214007807b0ce214540cf822901ea08b432c866103c201a41b78025011201da012c19f08c2009407a800f120618342b74069810a1454007822d01ea067c11486710cb219840f08089033e19c407a822d001e01dc481806913a501ee338819f01ea08b400780b100ee004c043807b15f62ac4245806911e901ee3388515010a19640cf866103c2003c058822d0026021c1d0807b04fe04bc882853c810f003c11680770a2a021432c819f0cc20784336807b01ea118463990a3032e04dc57d882f010e15e408f4089927a02248828270816303d40cf8b4c810f067c07a800f0a2a1b142dd8565120501a60cf800f0a2a021c1d080692322291c22d40878a5e0dfc2ac4085833e1742012c08701ea0214012819f045a1454899822908720efa043c19f0a2a464403480250249021611680f5001e01dc0cf81731206021c04280f501d600940118017033e003c28a80b11a720e8488684850af612e442a846e82e7003c116807701d600940118017033e03d428a8173120602c425c88550aca0ef411f82fe82e703ac00b800f1f7a05ca075c22d033e1184297807b0432061c28a80eb0ab20dfc07a800f08a602ae05581ea8433067c28a852f01d603d41168025043208a418082718b7a0efa0c3c27f010e3d12075c19f003a1fec25480f5045a003c29f818700ee23fc26c841510ce123407585e1152a2a2c20c88b8833f067c1398557033e01ec07a896d04e202cc0844271a13e094a0cfc55705ee067c11480f5058e250c1148557045a145413c854704e10b1e2a785570c1e08b428a82c7128509ce338807b01ea14542bb8243048a09cc22090e90b7a1eda0cfc22d001e067a17bc55701ea1f52138c577045a14542d58279039e436c34842698b4610220eac91d01ee03e44d2419f86ea128403b411f98ae094a07ac22d001e056c07a819f0c2e19c4116800f0a9e047c0ea80ef0ae215f48b78733250d075608f80f5033e08b40078a6b025e2374347861700ba19c400785150b4600ac3ec8a1a823f03d408f822d001e29ac46e8a57080d067e07a8b04824b14f41e2411f8a2a03d408f852f001e08b42ac815b00ba049439987d9137d0496007822d0a2a047c07a852f0ab2056c11482690e1e01ec02e90430ce216ec8b790f104e615f41748577062e094a08fc0f5045a003c28a815b14d625b446e92db0a2a153c03d805d157a19c408f83b70772296208fcb9d080e387446d40f58ce208b4007851501ea155c08f8399008a410c5359133024a1544114908304e2174428a834d03aa067a138c00f045a29ac33885150bc6038c11f806283ab16cc203419f8a561984369853c82bb37e40668d90824b155c08f904118e6132a08fc11f0782155c07a8671045a003c28a853f0f3e0494899910520be2094374805d0776115454882f70cea0c9c4b2885710810496116800f2085047e2ab9040820b173c0c585b9062503d6116800f02b503ae3038c35233902c6633856a80fb13ec1dc8888801f14540cf86710bea2f0c05880f50b6e16f41fc833f0a5a0f3c30e84790a7e03ac2e8807d223e04243ec90c502620574007811f049a09c4082411f879e203c49580cd0a86213431888d6820b07f44b2920f109a108408240eb9786049428a819f0ce217d405880f518a20cfc296822d081a41bc1148be5023e03aa092c515033e19c42fa8bc3016203d427d8c51067e14b430e8be50606126a07ac55b0d8902c630e90ff033e0f1c0598125016202ac338861d0b7a16dc0ea810901e903ae0758062878f0f1c03d861d2082094a092c53f08f218745e1876d00fa049445288ff082a220c305920d23a90b8654c849a81eb23fc452888309b203d41708196878f187428a83c70b9a1aec2ba43c79786154419f852d0ce2067c28a86610bce091427343bf973624f219fc61d0f3d00f601e8e3e836735dc14a8da0833f2f0c30e8515073a0e6c0d986711056103c19f83c7086e2ee426484c30cb2198425583bf033e0c042de905f045a08a45cd822d02ba21244c244378c3a01f42e8433f8736103c338861d0a2a16545c084070b76074403e85448367187423c853f036644ec30587c10e86068c948901111e106ce30e833f059e19c430e85150a261812009c00f06ea20ac6db81b3073a0e6c32d8dab1b5a143432687470e961d443d582291b2a1bdc22b8daf07f2163c6cb8561086e004c32385b109d106ce1ba882b0cb601dc0d9880c88a72ac403b41b386ea0e646d6800f2146065c4158db7045236546c2850f03661bfc3a890050fee114c3358db08c9b31a46c24375801e0dc403d865b1019003e326800f18e60dd2007c3cf001e0e64406400f8cca36ac6d6882b1b6e0f946398daf1ac2003c1148d948ccb0f3c28a83670742187482091331b5236743cc8d848cb736dc41c83dd18e636aa326c3cf1019145e37d8d8486eb358428b917b157a36dc62f819707ca36146d7865b01b10416082923f06e91916247927885d30bc424988eb0aae0ba22f2c49900ed13ce02e84f28b7f1d0494b4585824605f224ec4670939152e08489df032d)) (q (ReplayFast.packedGroup 6 0x16b4323873521c203d201bc6971f3237e46f28e271c6a35ac70d829d055a49aa004c37d1f7a005c00d86470ca2069c1f790a300de061c004803f1afe364415c81890a160cc431f82f507aa094c34d8dcb0af20f22004c18700de0df41b8865107de428c0668375006e142c3e48fe3001201c4743418780de0df43288c6307de428c0008dcf1d263b8c7c580cd053a0144905406f86fa318c0d390a307c201bc15c863f0f4a1c7c83c406f87c216b43cb85ad0a0e0f840c3837d0036191c28e90a3007e0ae42c5863f0f5e06243848d6d00de44cc6b8437586fa03340d3837486fb19b400d437587de428c03f8b7f057218fc442841b110d0ae6046801a843f07c4442403d8a2210fc01e41179ca6087c747402980520934122863b145100a601486bf23e208b412681a70cc22d8c08b82f10d120ae436e81db12da1b9c1d442b9a20a0dd44b6411785720bcc440831d022d0dd634a822d20260e948f682b8805314e40d4802905e60ebc4b6402988fa00a45b141218ce20482139c67104e50d9633886a880fb19c403e43638ce2158a071c67101c5018e338806286b719c43ba43538ce2156a1a7c6710c450d3633888cc869719c421d43458ce21b12181c67106050b3633882cc859719c416543438ce2202a19fc67117350cf6338863485d319c437442e18ce2291a13bc671096d00ae338802a84ab19c45c042298ce22092108c6710b2d078e338859a839719c428141c78ce20d120e2c67106c505661d5882c81af035c2f2407b873a08ba00dc4c90036188403d81930396069c007851d0ca2428c8ec88c7010e1d5c1f085690b0603e43458ddb06fa374203dc193039614741b890a30ba2125431091d902b21d5c03d80878f46021c04441599272107442f401b8a3a20cc48390031f7a006c00b8015034e194485181c51052071c0ac41c5801e1e142c88b30832717440c3c6210495056628e8c6720060b8205ec0cd04a9029604b87c708420b4453e403f9b0e0094000803f014a0fbc6e082450492358a052cdb9014a02f46e040a59b720f74798403f800236640528db9007e02f46e085ad0ac209da05ecf3108fa36a41ef83d11ac636ec52b80bc814b02941f78dc0814b36642b080a50002142c2d685890f5e1c246398158814b0f846398d6281370f74284403784920fbc01b80950a16370406681591fca463c7f18707026200247b586e101360e5c0c180a5026e10420acc50b0e6a1d4c6b140bd808602f46de844918e636e205ec03b0536000410887070e9a142c6398db9206e0dac05e8dc0824310ec0c840b18d6202c41a7873f0f76452454788b7082e2a2208bc1090451032623f9024812f04843388b090192045c56380971622150c23d82e91601025e0648b09158e404439e87b10e821bcc3c8873f0ee2045c09088e5083a1adc19e8ac908f211ec580873308521ffc4e48159149a03f432781930ca6113c2ae80971079045e064818712d103260648969158e0b7452640c99612048419e80c9015e01746068aad16222b1c18f907508f211ec53581c50d322c02064cb09139223940f98121067a2b1c35b896d11ba056483a835308f211ec3a08b010de6048c0648a6b149a0b448968a7f160e2edc7d9821513f2167408b4159958e27241938a4c82432c3c09089c9158e2c242438ffd149904865878b09090e2ecc3b181e3067a07dc02e812102b22a0c54f41e3a40e2c3c19e896920ce0cfc5888ac703c60ca452641e392d20d3c0f681e323490cfe0538628867b29341678b09158e40443a08791067a443c4b4433d867e27241678b09158e404439e87b10e821e4419e8c0d16210cfe1678b09158e40443a087910f9a061c58782f112d10cf64728b0903e60ca45378bd10c5a2c3c0578aac848344142e8905f04810c4e2148b4083ff009411741d983fe0762180c57f06b50bfe2d6862e85ef12bc1d942ef9e5616b479640a59c2e3dd43a78dbc813b21fc21089c880ff027463980250002141c03f8ec71b0e2b2c2d680a51d6604ec50c92b8814b00940008c731bda361c16082271d2901fe03f8c731bd901fe03f809d87de3b2a03fc00f1b0e0254565807f1d860e5c04e407f812a003c0008d870b5a141c565807e813b00042d688e480ff00b405240019d9200047bb83ef1eca3cc41e783d11eda15b43b740019b7e0bfc17b8301100a3b2428780011b7e00c410787030f563db47f686ff1fa23bcc63884190512091478340019b7e0bfc1228ec90a1e36fc018820f0e061eac38386d70dfe0bfc17b8f071fa236fc1138f3f06023db4402807f05123fb404e841905de3da4000839702763dca180c3e9034d0bfe764871f1c310bde7b283dd1e623b22177c3f907f64ab47b442c7a3e209fa15bc83d0567138415b4293821e0b7c525428f8936153213cc47d068609e4127828e84ff0a3c13cc34b032e0a741498ea684eb20ac0b78247049e119475440c189ce0302139c6130c36147436e81db0436134c180427185e209cc2ab827084e709c424a86870a3a09cc02284b306ee0e9c5358409045e10c484c427384ea09c61388abd02b509c624988dd157a10341b890d707ca1f3a11fcb03092e01da003cfbf000d08a6298804284330cf40c58042817302e44e341eb86ca271a0cfc10903aa065a0c3cb0909122eca0b9c987167d049600185d0823f) (ReplayFast.packedGroup 6 0x17640ed84bf0fb2018409585fd092e2c0c7ce810f12d6024200ec3cd003a1b1a01bc3fd23c22eaa005c02107ca0ea423c80e9097e0fb425c83cf0cb21984336866900d2191c09786dd03b6077c104846710a200e412982a7093647dc58f813107f20bd417581ff058616cc0b0906f01da002c01b81c906d63cc43a4874b0eca1eac213858b02b9072601c8851040607246b28d890492371a101ced51e5a2ebc7c141c98b1601ac3d48e211bde1b0c07a4037807e00dc708806b1ecd00de7988acb1211002e0e4800b000200fc2d68e1b05723d9a005c03910a2002c0e98297006d074e6c785ad1b21002e428800b03a60a2c13a85ad1d5d074e10f88af12f248340e9836b12121d1c06687211bd20aa410141d39bde1414495400b852e084c3ed8a970dfe0bbc00586fc8393214400984df101e03347f240e980420f941d18097097e0fb425c83cf0cb21984336866900d2094c428803923ee1a6c1fc80e91496072493490f716062d9c5da8297047e089c1078f310dfe1d445b741c980d244142ec8695038a102c0e881c920be082c0e9832103fd074e034810f08f20a0c24b8bf10e1e10341678091843e46940c34021804a00846398091074625b2048c0250cda0d0c0108c7300d2441480b8a57096204bc1ff86dd0b4a12f435f8467093608744638c05058d00864b68069068612c433681d320be19a43308659097a00940488253220a0f242de85d30a3a20ec1d48201004208241ff823b0999074e03486690cda074c048c09104a50d0e0349105196619b4334901504a50c8615f85eb06b90c46404810880c70744031430da3b2154a183c1cb10f60c6c4bc42b195f626442c1898c846b28cc44e84211461049e29482cf00d209c410d85d50882071409389e10c6d084687d906b0be647b20cdc2b107b23bfa0b3c1670c85064e0cd8fd482f337ec14a8dd282df0f84376903481b33d2c75e8f5d0df6383204dc3a5012d022e10f809310cd00d6045805a802705bc04d8dab07de36dc63980131ac236d428385ad0422065c01a80d9007e062411a83071b2e36bc048857907ca0f2c125863f097a174206cc211032e026c6d5816f0cda03646d783e502f2064c6d8844500ed036604d8dab0a3a151c6ce8211032e31cc6b083ef1b6e361414a80d88423026c6d58211007e0b4684f82c984e24102108c09b1b56147402283771b5e12cc6ce8c731ac20fbc6db8d85052203620b7c09b1b560fbc63988388137026c6db816f0422026c4158db681370d9c1648dab07ba004c1688daf0abe36d46d5890b01350b466d58a57032e09346c2803f053a433a164cdab0a2e3582142c6b51491097e1388880847b37846ec83d7088612ac6ef41e7866a12b20e6ca41113e108451f41cb90fa270421089c280e3167412f40238fde108406d4017802e008c7de834321ad01a6034866d0a7201c4067810901df010c4ef810900861a7c21081d4819f09c40f3407180d21964334866d0d72033c0e6869d01de292c04b80711f4d033e2e485cb038e2372034c0cf00d1041e14288d080d317242e58069038e2292067c0cf064e17242e58069038e1052067c5390b92172c03481c7110501a62e586590d7219b40e586590d72033c2f780690a7224440e6896508f608f408384b922c908f629c837b0842479a034c5cb0cb21ae406785ef01de0ecc34e81cd0cda14e4034831b064e072c4d989ab05a201dc23f831d06fa09c41d440698cb21a741d985390d7207342e5866d0396033c2f685c9158617bc164806904e203bc1d48539063901a6084830d15fa0a2c0348e5d064211fc4a841cb839a033c188823d03950df618d8327122d0dee43c909111390dd60fb925286e30e0c1d241558d5e055219fc131067d0abe34782ae801b074400643638cda29d2090c47d04a5038e19d8120802708b400940198032038a169c4ed05a502060d4808084eb09d4758435b892a0e3a1a9c2ad20510cfe24484ce855f1a3415742098412033a198c2ad0e450bee347835a85a713ec1a942c591560ca448640e7a08e039a15cc0cd07610ab613685990501087e3f8884d043e0bea140c82b0423292c0c3809705020ca413683cf07de11f412781fd00e20b740ff87d506c60842142c42b119d0a0690c8b0c848f44e41bd420b85861b0206bce1f1da23e1430a8ef8810719a459183cf01ae091c415824f010611f423283ef149601c40fe40d784da020c23e875b0a3220ac2c9833f058a33ac0eb85d1105611f401286870415020e15682b91056250c23e82ad01060a1427b84ef048e0a0412782b9105640242e085f7039e11cc06b42b9855a020c142828109de13dc23e9043048e093c2fb408388fa0ab415c826d003e08948de808309ee091c2cc824f171e1a0c1a786d0857311f40ff421184460842156c26d08fa00942de8a3b0421082e20588dc805734e40158b02830f1f1c464415f94da269c0af8a3281b71fb440382dd05a622ca052c07f1d81023e4ad80da810b0dbc5f24071814a082a037c3470176197a035c0cd00d61da42134037a19e084c5f3884480130fdc0478830800b0fbc85181a718c619440048697006e37dc7128d69000a378c02882b90c7e03dc54b4037a1460fbc0d38c630ca20df400480371f32006c0378d67195e3572037c6970c8e01bc6f885ad18ea021441f87a080df)))) (q (q (q (ReplayFast.packedGroup 6 0x1c40e686b7063222b42df80af0676269c0488070815f0c6403888ad03e629b405788af017603263a0879117a102ee16d81cc815f29b40e68319114a292c03880af0b0a41fc52f87410f22081c4d3847b14cd02be49d8071039a0c6448740918f221f3203cc06914da0cac0cc80af134d01d603489c5015e2b02038ca6500df01bc5258071115e033c03a406f80de25e403888af00f210840e688a5118e0eac1db8a610902024203ac079084201c4457806f03aa24e406d873b0e2e1cfc3bc86eb0e8225e40e681f10682208441188a51496279c2cf80bb0f66027c52e8075022a0324128813f0ffa0b5c03380652252058c0b240db80de25e403c8421039a01c44578c6d012301a4534406f80e222bc03c8421039a07c44528a4b118e0ab404889e7040e01a4059893907ee12ec1b7836d14c201bc06d80fb0ce628c419a830c81f7167c15687830f0e1c6c3a1903b0f66205c1188215059e0b2c3f7406f918e0ab405984bb14c2292c1fb836d06de22944f38381091e204c1cb8a5d067a101408a868f055608d43da816d00dd024603888af00f210844528a4b118e10641d583b714c201a4534862b13ce167c10380fb08f2123c52e842b09461e043c187790e36046c04880570f6503ee03888af149601e421089e7114a231c1db8a6100d229a431583ab039a07c406d84a30f061e1c38d8743207609bc40b9081046228c41678319069e2cda06dc42908560c1452e409194ba24e403a927280f301c4457807900d222c203cc0791152228403888af118e22941db8091013f05f40eb90ac8123231c03c88a9114a22ac1db88a708f6073483a8319063e11ac44e4079914201c445788a5115601e42c288a7159a081c4bc407d891e05f4182837f03ae10a40ac840680f322ac04881ef0f16122445283f90c56228403888af039a251406d82d7111601e432288a680f31df438b842b0372129c02b81bb106901c609188ab1496231c3568487025e22a4038836706de0db403c88b10c5601f445385df08561ca4225864b0ee616b43df8ade80fb229452588c706fe01f462882e1060647b421480910896138c0f7407994960d9c4558487109622942ff808d12f21f340b481e90f1e1e2c3c687710efa1bc40a083ab00f2063434f92f3114e10ac22540798756121c03c81030f9a1e34378878b0efa07a40b483f9211a063c42f80fb25e6027c45386db08563f44268410383d20624282407180e2231c2ff810280e3048c455812f1152121c42588a51496231c15686ad0bfe25e43e6816903d21e3c3c5878d0ef21c5c3be86f102820eac1fb888b012a167c0c6869f25e6229c2ef842b0d42117c1bc81bf080a01c42b3825c828305a445588a514961f0c25288a708520dfc55c8bf1012224b48e0889a825f048c46385ff0972135c45841238bfe108409188c70972135c5344123839a10844528a4b025e279c1bf815d12f205042488123157242a410890bc828302ec2ff8939021207544a38141086644bc3718319046208545e5415d83e21084463815d097e108449c92490e7a1ec42ff894710062984534862b0c9616b4948412f8832108446388a514c229740e681f10bfe11540978171012210ac20f815d12f21f0c3da83ab0e2a279c897903b059e1c643bc8771217e0de42038bbb0819057653081f700ba02cc25f8a8514d22b04211412f8856177c3c087830ef21c6c22f811b217e06fc02b883513cd01be03787868257410c82f40e9819a04ec85b90f909e1030e55f82848173229426c82dd082902c641a87b32245027616782eb0161024649c885f084224ea01bc0f905ba11fc2ed403387ba00cc15981e48057001c03492c70056042408f85c5051d00ae003801d006e00ac1cf851504a900de00e80070cda01a42de85bb0b8a09fc22a8077014e00da015c01d000e0314034802b080643fc337403787d600dc047c1d50d3e10844ef40379d023a241af8b328057007432c86610cda01a436e84090bfa07440618903006e0afc120802b011e12e4946403780d20a3c0538247128e108416c402b857e256c463400780d2001c23c896d149612e425f81870526150c05c4021813a271a003c0690cc2196401b801d07f219a4323802118e602444c0802b1da63b8c0038ed88057008404880e90055001e2af89e3000e1f5a074c09700d234e4336866912da043c2d684bf0c063b2c75f82eb048a039c18e409180d200ac0108c730cc2196401b801d07f219b4334809112da0f3c25f8097021e16b42d785a90c02180c0c3821f048a0d0442180e90e763c447bf8f670cae0bf438a40e980d234e43368b0318e6007432c8669048a3cc41e783d3005228a4049831c8123191c42883f912da0f3c0308f7d1f12149c3d38fd105120914787406192ee25b2015c02118e601a43308659006e0074334864700c203a40488f8d00563e4a074cf7b00563e1a048c96d079e48d2030cbb5012d00de28a81e080570fe428785270f4e1ebc7e887091f5e083a010c01d0cb21984336866900d225b41fb851d157a008469c802b217a09a2010c96d07ee147455e8069149644cc4ad401d804a008403491050d1212fc1f684b90cda19a4074800b006e1b7400e83930bf6176412982310ec6025c08781870122121c471912f13ed00763308659004212e4034910501d2002c00e80370dba) (ReplayFast.packedGroup 6 0xab412980571e8a004c0fe80ad101e12ec06080cd0056047c03e823300d9010601a8009021206a42208059000e03b402d82ad00ae11e41ff837f07ee387408a403580120424003849908d21bd402c81a9006a0ffc46e4035855a1eb2004c00702a200d400480410c720094372822e801300d408d800900ba1f641568059000e040c299853b0a5e01cc07d835a80e7125c1c488dc806b046c00482ad00b2001c039803507ed01ce003839b092a046c1e7800903a202dc02e87d902a204c402c805708f203b404a824d0082091431c830f0ed61db432c80db043e170c25c83f9045e085403d81cb02ce063437786f10e2e1e34061812f00e61acc217412f95ca20d44f940c390821f344b2407b80ae01ec0fe907505be10945a380c313b5046e00481d100ba1f642da800712da124408d81350a89046e1ff88ef072900260a7805d00b2015c367871302c2002426183b502fe25b410f82ad08f2125415d8e1d03460d4481f90750de21cf423a4009829e017438986cf055a0164003800907360fdc258800b098900260a7805d0e261b3c3ec8149055a0164003811b072213d4004411b829e017438982ad00b2001c92d80070d9e01743ec876b055e22d208ac49b00d202b657d81a30f720b7403681150c81016600384b3008a0e5c328847901da1b9402c82cf02a2127488f8441059a1f540c3854314fa12fc08980ac80b3001c1cb84b30dca313c117400780b2001c84f40ad830e1f542a1836100da1aac5a440598236001c07680250c32042422091c90322174426982810bfe18440ff8225015a152425983730132004c7a28058815b03b44f080ad0132011412990e900262ba402c83cf16c9016606c80591d6e2cbc75a411b800e089c08d812397d6188400186cc823f0b14469411b800e042202cc85101b23cc43658f42800f016400380250745041e19b84b9030104164f98a1114e6281206dc013007e0a5c1458d8280b30174003805902a201141ce87d90b6a125406d81c30401036e344822480f70c9c183405982a201ec003c151000e4b7462784b304e2036c275822f02a201643ad8496800f041400382ad02a201743ec85b50c2201a42698225212e152436f804106121b3c8fd835312d9001e0a8810500ba1f642e88689092e08942e38bf10d9e3ee400391fa820b05440ff4103a3ea03ee1ff83f681b701740a787548177241c082407d879e0fe411988d511b22344315888f040e167c43384db0f161c5c3be807d119e041c3da84a3207a1c540dd825c8047008c41340af9d963d04053c29b0085027e4b6835311b9024613f805680b30164112403587fe00d203cc003067101c61db837f05a64ba42028435038e0d14423402b805601e403891e900d221d203cc07110b621c403c887500ae0cb443784d90faa106c57d83b709ae027c241907510c501e6438886f097201e2038c02b00d201c2015c05710de00ac439407190ea21c4038886310de41fc20d907509b21f543a08afb090e120c25d873910e601f4436407988362bea038c86300df0ca402b402b80de01c4053802b090e01e42108543180501e605384870a86257a038c07100f101be2ff85d08057121c01587eb0f7a1e3c3ca87710f761d0c226806f085202bc04888750e8a218a048c5ff01221d144a0895f0bf604b47ea849f083248ec4ac4091932a02444a740af805617fc05789b10bfe00ac05787eb0f7a1e543a187450842257a057c87510c644e449a886a81233f542fd812d093e48ec2724079923e216a015c7eb0faa136415684870d5e17fc3de85050f1e0d9c3b8844d085201e404884b507ba00aa048c109023e171403b4071890e1abc2ff80fd03d21f34282878f0f1a17441b387710de211348dd842900e101e624d800f15e901c60c1801d00e22bec261841d08364324462407183d20ab425c83f7012a06340b4886d0842262a037c2d50265015e0378071118e292c452809100ae01e451180bb01b6269c3e680af0f16124428d92f3060a1df453183ab0625036e03c8a2300ae17fc03888ad03e6036c1338d3f14d902be52f848703061f343c78779023602ba05dc079144624ec08980570bfe24b403886af17221dec53680db134d01e602b85ff114a292c46380bb020601e41bf9279025a17ec169847717d215441a2855522a208ac42c407980ae01c407d8079134d040e05d80fb13be01c402b8487134e1f343c7877106ce114207dc0bb00e2015c24385ff114a292c45681f3146e036c5368bd10b42175c0aa878f0bb214fc52f877106fe49e4096847708522fa41b3844a81b712fc46340bb80ae229452588c700e2036c05d89a700ba07dc05981cd097e2a145368a931465036e24892788177060c038805700f3121c04888a5118e297c03c80af94c60edc23584b902bd01e602b85df00e21f343c5877d0e2e1e3c3bc8487115a105c4258bf90f6a1f0c21586790e2a117c0df825d13d1015e0e688af00d229b44568071082e212c4528a4b118e02bc195831f00f2269c25d893b14c618ac88784890f1e1e2c3bc87170efa01f452f811b085606e42fc84a3207a015c33e8715037609844f440af915e01a453688a5149601c483f87410f2222b40f987dd121e11ec49d858514bd02464528a4b00e20c640e680af06760cdc4d38a33012222bc849893b0b0a2a6c23d8a5e8123)) (q (ReplayFast.packedGroup 6 0xa740268f3112a6002c1eb406188fa00fc00081571c2a19dc798801d0335012e00f802717d6000c3109105000e00f423e822d10a2089c02b82a7057a0bac0fc80a10936083c0bd86ff0e1603bc14e804b1e620f3c0148047024243a41988129099901367278e830cee35da025ce831c9e31bc6bb4027809600d400f80610e1e007c1a5819105020094428806101c207fc07f8bc7041e1c0436187050e6e1c1c3a686d704a608c436f82f5042a001c07680570306098c11082c300ce0264092801301b217fc31384dd162e219c351859f0162148438c8717004e1c9c39d829f06aa0cbc3248e0f103a3d32025c0650e1e00941178065042a0a9c070803502123e6c098821f000e020c42886df05ea015c0768347003e098c5e38253041e08c438287010e6e1b0c03782970026036454b8fe50096013412c871d0e2e1ff439d80710ba2210c323832f030a203c00e8faa80e317fc03a842109b901be4288bc7041e1c0436187050e5e00fc0008a970692012c12c87190e2e1c9c39d829f0c064ae484082e680cb007c030c02500ae01940098197053a3cd400081fd080203e422383cf04da14d479d8f3906b23cda029c5ad01e9007e8208025003d00ee7808f4d00a6381a00fc01f000e1b7c1268335075201a404f401f8cda17440308227048608b403785bd0cda303c2ff82ed0c3648448b9900906162e0c00f82f507521d6404d88e900e2093401d407196a63cc201dc03d10a2083c37f871100e6035c01d899d1e123c2c6cd838b1e1d01860378025075201bc0ad87d500c201c2037c66d17d601ba039ce211aca19dc6ff406f849a01cc037866d181e07fc79885d1091e0f3c00783a31c3a2d6c1fe82f680e701bc02b866d181e3cc404b88e91e8a160c14d83df1bc901be1268c0f001e00f4428820f0e021b0c02b807300de0eb426e40738c120362038c0710026371409c8d7680e340b492f406f8b5a3d347428e23017a3722036c60d00d209aa01dce851f123bec01d851e80cf1b7c266870e80cb0a5c053405b8caa1f9a02cc043052a3b92020c3a712060dfc4e940378be20bb45c3858d069900d601b8035111e10844fa403793e600d602c8035008221a40378b7d0e7e1bac098803700ae01b44cb807102860194194805a80cb00d40208131006e27dc39f806500ce00d401b889300de11e440f92791629019e01a806700b712fc02d4067806a0104098803700de01b440888150e4e21a40f68057068217a439883850cfa17742a083010dfe1cd40fd4065806a0104098803700de01b444987bb0e4e21a402b86b505e627ac00981910bc2085c068806700ca284c4ab8137036e0a92038c035008204c401b806f00e2224a02cc035008201bc098803711260164038c41f13f5016601a8041026200dc02b886900de2df43a086f300b200d40208131006e015c03889f6808300d4020806d80da2842020c03500de02dc02b804105be01bc44989f7132e205c39e87b1083e27ec0398a130fd2282c038c893006a01bc20c8a0100e20412039c0570082265c16f806f1126205c3a086f3097201660798a0a808300d4020805900b601cc03d8a1080e700d402c805b097e25b402b803500b2016c19d84bd03ee017483b808d03ba038c1138101070e11e40a5807900064a3406183650636046404e405b812a284a02cc057006a016c44989f703ba0412020c035124e00de0608094806b00d401b806f0842224201bc9f7006b01bc020842100b2097c493805900de010401a806900ae0b7407c8037102e1cfc39e87270f62284c502832900860a7c8a1810904c6282c0f380c3019209944f5405980de010424a848f00ae0164493803714090166210806e808301a444988990082081c02c802a808301cc4494035806a0104449403580d20c6403786b5252e1cf43d8807d006a0cd4061862d209900d6020803513d60bb4067892700ae0b740cf4035808201a403e8319054e03341788b57092a1c3c01a40cd932e01bc35a92970e7e1bac0f8892701ee0b5c08991cf01d204f203eca13008301bc210804100d22262020c64700820cd4039c87700ae14dc06a802a80df015c0378a17141e01f44cc807300d2285203ec06f142e283c44a84bf083a27f2037c06f12520164507406f812e033c3238095141d0166037890e8083010403e88988083025406680db112a27d44cc841d00b201044fe40db8842223c91b80d5121e00aa06ac0cf112103360618095019a223c18f890f0056081c44840cd812a030c21089f5063e025c103890f12510326176875c818727bc446842113d901ee034806d80da01ea060c07b083a108450a892913fa27d417184bf067e266205bc42100f5025603d805b00fb108450b407b912e015c243888f05be150a039c4871ff9016e02d889700ae223c03980c90e8901ce0fa888e80b7016c036c4211429016e02d8421125227d4171848d0a85016e02d842113ea015c04b87e303ba281a02dc05b0842266202dc41d084227f44fa80590083010404b40598842105c501404198da1d043c8832b20ea22540f881ef0c7a11ec4948a0d0a36281a01ac2fb040e410c18b40118b0623a2004c8c908422b12003c007001204240d080410dea03542348aef09360bb40048109000e010437a8469093606a484f81a10022044401a844100b211e4076809900d2) (ReplayFast.packedGroup 6 0x760058edf1b1a149474c400d801a0ea200ac0f915f50036002801506de0db400e8227004e12fc1d3800d0a52472408580dd1032134c30d8613072a03c437a400d874e00540028057003a089c01384bf06da134c10d806d0c3647642ea85b10b72076c25d83e5006215cc00640318016476403f895b0aa609f2006c00b059e0c640d2800d033a06bc176870d0076017c069805310ce252c051817308460f6c27c84211181007627982072081005600e8227074e009c56b8fbd00da1474139801500d213040ba84d3072a0ff413b401d800a0b242794005800a007411380310016001c639803d011e38dc7238e4505fe38fa018c005003a31cc0038227026209345f582eb0016015c01e8851048a0d8c07387d3150200c44b2920f0842074c20d89088063002c76582ff1d290016113801d000e00147cc802f90a200ba002c01d08ba002c00e8057000e013403f8397044e1f4c310851d17d600a426a80050d9a16e41b7814b02a6048419280310b5a1b22018d20f02ee018c82f402f805e00c2026c785003b0074026808107e21712026c5c5009a007402281090b6a18e4086827101be0904090404d809e007201dc00b00763b8a00ec5c50016018403f851d00b2015c00e895b00ca01a402682f280cb147400e8b6b0315018628e866d23b22db202dc00b17da3b7a02cc00b00ae01b428e9049085a016403f80bb226644144ad905f05d201844b24059885a4102029cee11d3236346fa81d91dad013603680c6805f002c4288cd9005d01062d680008077002c6fb8d8f1d360b9475240338b5a00ca017c02f0076002c6fb8d8f0c4a3a6a018c00b006100ee2d682b6806337e46c88e9d0c4a3b52017c00b1b123a5c76982c11bdd009e00580411d323b7c7708d8d058237d2008c011012d002e0138057001600c4017802500b100be02b8027006200ec0038083005e002c126802501b20a34037403b8016009402d4031805e009c02b800b007602440038083006200fc14b80128063019400580910a7e08bc28580310e6a1bfc38387010ea21b5c3618459009a0a441468f370cea095c878404d806214fc11787350dfe1d4438386d70a161c0436184590e9a002c048804d052e3c7c81b8f24809b002c78b8f1504ae110c8788f18807701340038083004e142c0178057001609345e38cd70e0e1d3401d8013051a36845e4836a8077015c013802f009a001c041824d178e335c38187ab0e0e1d3437082430a16002c029828d00760f3c0d5866d098d00ee5e38789101e3c0401d83e31e99014e013802f0a7e08bc0268007010609345e38cd70e021b0c82085ff00d206f426e8af700161b944748f2f1e4e160c798404d80ae009c017800b049e021c01e8cd70e021b0c0269040805f009c02b800b004a00bc029805980020a5c1488f1a80a7015c0058025004e00bc029805a805f009c012822f005e002c28e8091008a001c01280590016147404885d10d12441407181090fb208a41124065801601dc14b828d1e4100be0138057001600bc009828d053614746b88007008a368c0939040805f00bc029c045000e009c012822f0a3a014c02cc06904e21a4c10d91c9088207142a4822480a7002c2e890ed0cc6038c0da81da805f002c02b8279004e021c39a87010d8600bc026c5ff175100be005805704f2021c39a87010d8600c42e8864700a5009e113822d00ae002c013802f00ce016401f804d052202044bb8da080b3015c00580590fa600040408291079e3cc4795405980b202041e786771e62019202cc05900ad019e126802f804e089c116847d00ae002c0178067007e0a446d08bc91e61019e23e80570016019c000829100df381479586fb1e65019e02b847d001619dc0328f3110c20a446fe86fb1de9019602b800b02ae0a44773402f804e089c116802f009f06ac3368310805f11f402b800b005e01bc02786fb00e5013e00581b2805f1e140328057178e11f4428800b041e1c1c36b8067009e19dc0178925136e3cc2033c00b13ba3cc4224898e804f31cc013406188f6121c4a64027845a089c01380610a3a11f4005806702121864220855321d1019e23e800b05e2053402e90ed220a1d542da85b903a21caa030c05700162a3402680598cee002c02c829d017d01660058058804f0b44113822d08fa015c005802700c2019c0378071227a01ce6ad82951abd01c628583f280df002c0d84067801606546b74027844e08b423e805700ce002c01382951c0a1c7c799406788fa015c005867702f21d3c5b0406580ae002c6d286771dd101860058144809b002c01f829d052235c2005c5bd0052002a025c51d003900a61ab806921d9009e6f1871f1d25007e21088c8803b44cc03491d88017002c387800b004e0bb417581250211002e0058027045a089c014802708fa214401e9009096a007c02b804b041e1c1c3a6829d0a0216f4658917301ca0134798885316260f3c03082f30ba20da400e854480c30f3c885803d0bfe01a4030824505f2201428f8e5080c30f3c11e84c08097010c5a88f63088e3dc2014c01f00ae002c013822d044e0af41768f9d220a174400181f902f603bc14e804d1e620f3c025824500522a9c48181170a01012e23e801f008e04844a990e906620dc4266400b804e08b4113805708fa007c0038beb009640241b1824500c2))) (q (q (ReplayFast.packedGroup 5 0x20ac00a8003012216f4117800b00d2005c17d8067006600bc11c8b3706ae0e9484d8387099a466a019c03f0002006c01980ae805f452c19483271241005e067800b9056000c00b800b03221742005c82b002e000c017854b0016137a036c00b103501ae005863280cf002c1fa406580163ada031c00b1d6901860058ebc80bf002c151405b801637aa02cc00b1d65014e0058ebe809f002c74a404d80163b12023c00b054100f60058ec28077002c763403980163b2a00dc00b01490066005803f02763b1a00bc00b0006005400c834b002e04c41178057000e006c206906f04fe214401e876d220a1a242de86470ff2088401c824520aa0a1c35f83cf00760a644b2920f1ada38fc21089088077002c05780a524363a8201cc057000e09fc265823b005709ec26682c680330ea400a80030126056c02285d10c72428c882812b0b6a0fc48744017802a005c0158003003100ae001801b800e015c89a827e802f0ea4001904314d6056c00a834b0262002c294800300260054759822f074e137c1c6920f07f2005c12281c106660c5200bc00b1d7e37ac41b806a802b19b400580570006093412185d1002e11e40038495091e006c023822f145e33641d18b5b147a088400a835301560fdc0f187e507fe081200ac0150159006e003849500060e5c01380b9003600a40428c51041a008a00bc3a900061744343824300ae09c4036822f074e03ac4e8838d0be2005c0228109214602a42a44017801617c428e827107ea00ac8ec8017011227841b7824b083a0ac2017c16b05b1009e00580131d7a3afc74f8deb0e5a141c0b7401d8016004c75e80771d6e0e2c75c40198016004c75e8ebf00663ad2001c003003230344748027003a015c01d896d0166089c01c802e8077002c43380970d4e0d9c03f832912aa2b1407c92670a09009e01386210006025c00e909f0faa016c2d6800b1b223b8472381370fa9009e00e822705e600640018335093e002c04b8193144a2ed200ec2f10032000c60685d08033006408480268033000c02b8019004200741938186803b002c04b80411d9500661788003004e051c12680070076214401c800d044e17444b6801d160600640a686670cba0f0c08181ad020e032a00cc471218e0064342869509720ad200ec00b1da200741b5403b80062af4013403181fa0082013c00b0006025c02b802101fa391c2d68e44801b002c66c40058ba601a42ea4003800a003400182270245000e013800d000a077424a80b317d6441400184bd251a4054207811d018a0d32013c00d000e3e640138227005d009e0068005011a2faa006c005001a02cc00681a70751) (ReplayFast.packedGroup 4 0x25b424c812d046e040c0ce401180ae000c01a800b00d2005a000c00100ae000c0058011000e124c00d834b00d202444e5843d0081006e00080690006015c0088007006a002c00b81f703fe134c55d40178632087c01080fd002e2db2008c00b012e00d42cf800100ae0ab409880b5085a03b400f806911d2272c01f8039003600442c08909175a28843d9804900a2013c38c803d0f96466c393853b14e211b4036401f800201a418c8001085a03b4001808b208602d417d803500ae002c18b801784c6005604b859f03fe017c10a87250e4e1c5c39f87b321022322000c0250016025c01a859f000608bc10a8057002e001c821805d01da410400089cb0c3e169c82a82630462096c38c8727008e025c45f80150842239a00bc00b0006015c0878015032e0dd40184015812e22fc16f801e8003000402c803b0c06043a001c47d045a000a005c025001620ac0348003002e08bc00a80070882134c8e482250be2152402283a8803b01840298507003900564158003045e002c00a8069002e02442de8057005e123c014821b09a610f43fc822100660e1c020802b04a602cc01b8323047213f4035402b80560242020c0430036111c0264033802a000c048848f0b7a00a4117806916b61324262835307da11ac10c818b13be0104057402f80ae)) (q (ReplayFast.packedGroup 3 0x1f52003c0050002000c005824d000e250c3ea801300b6019c01680250bfe08bc8cd8abd0019001e01280050006002c00080350632015c3ea806701da0bec2ff8867055a08bc034801504c61b9402a875b039e03748788317003a026408540058002000c02b80070022003c048822f0b7a005c5f78004802f001c04885bd0052184403482ad00162e1c00b83871812001c129821b0055005e00588e9012e272c010804308c607ac210886480230004001824d048600440118025055a009a006c2ad001a250c03180610a460192008c0250002000c00580110932012c3ad4011800608bc111824d055a00040058011066a) (ReplayFast.packedGroup 1 0x10006002c002896b07cd00160008003001600140038069012e23a4006805706520022006c0590032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28188 : (runProg 6 (evenMask 217) (s28188,get4 s28188 0) p28188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h82 h84 h86 h88 h90 h104 h106 h110 h112 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4106 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5484 u87 87) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,Z6138,Z2019,Z2019⟩,⟨Z3079,Z6943,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z221 65),(R Z4759 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R Z5615 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,Z6314,Z2248,Z2248⟩,⟨(R u63 Z3247 63),Z7132,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z486,(R (R Z4890 u72 72) u112 112),Z486,Z486⟩,⟨Z1465,(R (R Z5776 u36 36) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2538 113),Z6548,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z7424,Z3489,Z3489⟩⟩,⟨⟨Z669,(R Z5043 u112 112),Z669,Z669⟩,⟨Z1797,(R Z5990 u68 68),Z1797,Z1797⟩,⟨Z2764,(R (R Z6749 u68 68) u82 82),Z2764,Z2764⟩,⟨Z3737,Z7754,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4405 u90 90) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z951 84),(R (R Z5517 u90 90) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2050 40),(R Z6184 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u122 Z3113 122),Z6998,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4816 u36 36) u72 72) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1312 u58 58),(R Z5658 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z7191 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4920,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1506,(R (R Z5811 u112 112) u120 120),Z1506,Z1506⟩,⟨(R u49 Z2596 49),Z6592,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,Z7583,Z3553,Z3553⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z5105 u36 36) u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6032,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2821 63),(R Z6808 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4576 u36 36) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2135,(R Z6216 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3164 127),(R Z7047 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4844 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z5704 u112 112),Z1381,Z1381⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6464,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3319,(R Z7238 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z588,(R Z4980 u96 96),Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6663,Z2658,Z2658⟩,⟨Z3618,Z7641,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5144 u96 96) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z6066,Z1912,Z1912⟩,⟨(R u113 Z2953 113),(R Z6837 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4738 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R Z5577 u90 90) u112 112),Z1155,Z1155⟩,⟨Z2214,Z6260,Z2214,Z2214⟩,⟨(R u122 (R u110 Z3215 110) 122),Z7105,(R u122 (R u110 Z3215 110) 122),(R u122 (R u110 Z3215 110) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4863 u36 36) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5743 u96 96) u112 112),Z1410,Z1410⟩,⟨(R u49 Z2514 49),Z6512,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z7285 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z5010 u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5956 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6719 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z7691,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5419 u87 87) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1940 40),Z6108,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z3025 63),Z6896,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4154,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5497 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z6152,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3094 u58 58),Z6974,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4766 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z5626,Z1287,Z1287⟩,⟨(R u42 Z2255 42),Z6338,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3251 127),Z7147,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4898 u72 72) u112 112) u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1479,(R (R (R Z5783 u36 36) u112 112) u120 120),Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z6559,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7444,Z3496,Z3496⟩⟩,⟨⟨Z688,(R Z5047 u112 112),Z688,Z688⟩,⟨Z1808,(R Z5998 u68 68),Z1808,Z1808⟩,⟨(R Z2776 u22 22),(R (R Z6754 u68 68) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3756,Z7766,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4454 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5521 u90 90) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2083,(R Z6192 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3125 63),Z7011,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z282,(R (R Z4821 u72 72) u90 90),Z282,Z282⟩,⟨Z1343,(R Z5662 u96 96),Z1343,Z1343⟩,⟨(R Z2319 u46 46),Z6432,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3267 63),(R Z7216 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4963 u87 87) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,(R Z5815 u120 120),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z6608,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z7592,Z3572,Z3572⟩⟩,⟨⟨(R u110 Z715 110),(R Z5114 u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6038,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u40 Z2865 40),(R Z6818 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R Z4634 u112 112),Z88,Z88⟩,⟨(R u86 Z1110 86),(R (R Z5545 u36 36) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2151 42),(R Z6226 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3186,Z7055,Z3186,Z3186⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1390,(R (R Z5715 u36 36) u96 96),Z1390,Z1390⟩,⟨(R (R u110 (R Z2400 u106 106) 110) u112 112),Z6482,(R (R u110 (R Z2400 u106 106) 110) u112 112),(R (R u110 (R Z2400 u106 106) 110) u112 112)⟩,⟨Z3325,(R Z7245 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z595,(R Z4987 u112 112),Z595,Z595⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5870 u112 112) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6668,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3633,Z7647,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5154 u36 36) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,Z6080,Z1920,Z1920⟩,⟨(R u122 Z2992 122),(R Z6846 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4743 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1241,(R (R Z5583 u90 90) u112 112),Z1241,Z1241⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨(R u122 (R u110 Z3220 110) 122),Z7110,(R u122 (R u110 Z3220 110) 122),(R u122 (R u110 Z3220 110) 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4867 u36 36) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1420 u20 20),(R (R Z5749 u96 96) u112 112),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7327,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5018 u36 36) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u42 Z1730 42),(R (R Z5962 u68 68) u82 82),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2727 113),(R Z6728 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3696,Z7702,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R u63 Z3037 63),(R Z6904 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3990 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4353 u87 87) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z888 u20 20),(R (R Z5504 u87 87) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z2033 40),Z6162,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u122 Z3100 122),Z6982,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z5641,Z1293,Z1293⟩,⟨Z2277,Z6406,Z2277,Z2277⟩,⟨(R u127 Z3255 127),Z7165,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,(R (R Z4902 u72 72) u120 120),Z512,Z512⟩,⟨Z1495,(R (R Z5787 u36 36) u120 120),Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z6564,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7451,Z3517,Z3517⟩⟩,⟨⟨(R Z695 u46 46),(R Z5053 u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1814,(R Z6010 u68 68),Z1814,Z1814⟩,⟨(R u86 Z2788 86),(R (R Z6762 u68 68) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3762,Z7835,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4498 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5528 u90 90) u112 112),Z1023,Z1023⟩,⟨Z2102,(R Z6198 u82 82),Z2102,Z2102⟩,⟨(R u63 Z3138 63),Z7028,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4825 u72 72) u90 90),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1355,Z5674,Z1355,Z1355⟩,⟨(R u110 Z2330 110),Z6444,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3271 63),(R Z7225 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,(R (R Z4968 u90 90) u96 96),Z565,Z565⟩,⟨(R Z1525 u22 22),(R (R Z5832 u112 112) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,Z7624,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z726 15),(R Z5128 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1893,Z6054,Z1893,Z1893⟩,⟨Z2912,(R Z6823 u68 68),Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4680 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5553 u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6244,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R Z3201 u46 46),Z7060,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4854 u72 72) u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1395,(R (R Z5722 u96 96) u120 120),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R Z7252 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z607,(R Z4991 u96 96),Z607,Z607⟩,⟨Z1629,Z5911,Z1629,Z1629⟩,⟨(R u84 Z2683 84),Z6682,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3642,Z7662,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z748 79),(R Z5168 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1925 40),Z6091,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),(R Z6884 u82 82),(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4748 u72 72) u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1254,(R (R Z5598 u36 36) u96 96),Z1254,Z1254⟩,⟨Z2237,Z6284,Z2237,Z2237⟩,⟨(R u63 Z3232 63),Z7116,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4872 u72 72) u112 112),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u84 Z1440 84),(R (R Z5757 u36 36) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2528 113),Z6534,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7345,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),(R Z5025 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1759 u106 106),(R Z5970 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2738 113),(R Z6735 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,Z7718,Z3710,Z3710⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5455 u87 87) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 Z1968 110),Z6126,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3051 127),(R Z6908 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4012 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4371 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z5509 u90 90),Z935,Z935⟩,⟨(R u40 Z2040 40),(R Z6172 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u122 Z3109 122),Z6989,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z262,(R (R Z4812 u72 72) u87 87),Z262,Z262⟩,⟨Z1300,(R Z5650 u120 120),Z1300,Z1300⟩,⟨(R (R Z2290 u106 106) u112 112),Z6412,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7183 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4910 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1500,Z5794,Z1500,Z1500⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6580,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3539,Z7572,Z3539,Z3539⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z5099 u87 87) u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1847,(R Z6022 u68 68),Z1847,Z1847⟩,⟨(R u86 Z2799 86),(R Z6782 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4538 u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R (R Z5533 u90 90) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2130 u106 106),(R Z6204 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3153 127),(R Z7040 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4834 u72 72) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,(R Z5694 u112 112),Z1366,Z1366⟩,⟨(R u110 Z2382 110),Z6456,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3291 127),(R Z7232 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z581,(R (R Z4975 u90 90) u112 112),Z581,Z581⟩,⟨Z1536,(R Z5853 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z6624,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7635,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z731 15),Z5136,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1900,Z6060,Z1900,Z1900⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6829 u68 68),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4714 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R (R Z5563 u90 90) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2204,Z6254,Z2204,Z2204⟩,⟨(R u122 (R u110 Z3209 110) 122),Z7071,(R u122 (R u110 Z3209 110) 122),(R u122 (R u110 Z3209 110) 122)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4858 u72 72) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,(R (R Z5729 u96 96) u120 120),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6500,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R Z7269 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z614,(R Z5004 u96 96),Z614,Z614⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5942,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u120 120),Z6704,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3651,Z7679,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5187 u112 112) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,Z6096,Z1931,Z1931⟩,⟨Z3018,Z6891,Z3018,Z3018⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4754 u72 72) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,(R (R Z5605 u96 96) u120 120),Z1260,Z1260⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u63 Z3238 63),Z7123,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4878 u72 72),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1454,(R (R Z5764 u36 36) u112 112),Z1454,Z1454⟩,⟨(R u113 Z2533 113),Z6539,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,Z7357,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),(R Z5032 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5984 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6742 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,Z7736,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z5470 u36 36) u87 87) u120 120),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨(R u127 Z3062 127),(R Z6915 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5485 u87 87) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨Z3091,Z6960,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z225 65),(R Z4760 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),Z5619,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2249,Z6318,Z2249,Z2249⟩,⟨(R u127 Z3248 127),Z7134,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z496,(R (R Z4891 u72 72) u120 120),Z496,Z496⟩,⟨Z1467,(R Z5777 u36 36),Z1467,Z1467⟩,⟨(R u113 Z2540 113),Z6551,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩,⟨⟨Z671,(R Z5044 u120 120),Z671,Z671⟩,⟨Z1798,(R Z5992 u68 68),Z1798,Z1798⟩,⟨Z2767,(R (R Z6751 u68 68) u82 82),Z2767,Z2767⟩,⟨Z3738,Z7757,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4407 u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R (R Z5518 u90 90) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z6186 u82 82),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z3116,Z6999,Z3116,Z3116⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4817 u72 72) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1313 u58 58),(R (R Z5659 u96 96) u112 112),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2316 u46 46),Z6426,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3264,(R Z7197 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4955 u87 87) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1507,(R Z5812 u112 112),Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6594,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,Z7585,Z3557,Z3557⟩⟩,⟨⟨(R u110 Z712 110),(R Z5109 u90 90),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6034 u82 82),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6813 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4580 u36 36) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5540 u90 90) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2138 42),(R Z6222 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3165 127),(R Z7048 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4845 u72 72) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R (R Z5708 u36 36) u96 96),Z1382,Z1382⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),Z6472,(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,⟨Z3320,(R Z7239 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z589,(R Z4981 u36 36),Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5863 u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),Z6664,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,Z7643,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5145 u96 96) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,Z6068,Z1913,Z1913⟩,⟨(R u113 Z2955 113),(R Z6842 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4740 u72 72) u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1235,(R (R Z5578 u90 90) u120 120),Z1235,Z1235⟩,⟨Z2217,Z6262,Z2217,Z2217⟩,⟨(R u122 Z3216 122),Z7107,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4864 u36 36) u72 72) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5744 u96 96) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z6514,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R Z7290 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),(R Z5011 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5958 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6720 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3670,Z7692,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,Z6110,Z1943,Z1943⟩,⟨(R u63 Z3031 63),Z6898,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4170,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5499 u87 87) u112 112),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2028 u104 104),Z6158,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3095 u58 58),Z6977,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1289,(R Z5628 u112 112),Z1289,Z1289⟩,⟨(R u42 Z2258 42),Z6340,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3252 127),Z7150,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4899 u72 72) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1480,(R (R Z5784 u36 36) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2545 49),Z6560,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,Z7447,Z3498,Z3498⟩⟩,⟨⟨Z692,(R Z5048 u120 120),Z692,Z692⟩,⟨Z1809,(R Z6000 u68 68),Z1809,Z1809⟩,⟨(R Z2777 u22 22),(R (R Z6756 u68 68) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3758,Z7794,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4458 u120 120),Z35,Z35⟩,⟨(R u84 Z1005 84),(R (R Z5522 u36 36) u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u42 Z2084 42),(R Z6194 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3127 63),Z7013,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1344,(R (R Z5668 u36 36) u112 112),Z1344,Z1344⟩,⟨(R u110 Z2326 110),Z6438,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3268 63),(R Z7217 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4964 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R Z5824 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z6610,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,Z7594,Z3578,Z3578⟩⟩,⟨⟨(R u110 Z716 110),Z5115,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨Z2870,(R Z6819 u68 68),Z2870,Z2870⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4636 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1112 86),(R (R (R Z5547 u36 36) u90 90) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6228 u82 82),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R Z3198 u46 46) u58 58),Z7056,(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4850 u72 72) u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1392,(R (R Z5716 u36 36) u96 96),Z1392,Z1392⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3326,(R Z7246 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z601,(R Z4988 u120 120),Z601,Z601⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6678,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3635,Z7649,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z745 79),(R Z5156 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,Z6082,Z1922,Z1922⟩,⟨(R u122 Z3002 122),(R Z6861 u68 68),(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4745 u72 72),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1242,(R (R Z5584 u90 90) u120 120),Z1242,Z1242⟩,⟨Z2229,Z6274,Z2229,Z2229⟩,⟨(R u122 Z3221 122),Z7112,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z455,(R Z4868 u72 72),Z455,Z455⟩,⟨(R u84 Z1428 84),(R (R Z5750 u96 96) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2525 113),Z6526,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,Z7330,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z630 15),(R Z5019 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1735 u36 36),(R (R Z5964 u68 68) u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6729 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3701,Z7703,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5439 u87 87) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 Z1958 110),Z6122,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u127 Z3045 127),(R Z6905 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4354 u87 87) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z889 u22 22),(R (R Z5505 u87 87) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2034 40),Z6163,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u122 Z3101 122),Z6984,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z244,(R (R (R Z4809 u72 72) u87 87) u112 112),Z244,Z244⟩,⟨Z1294,(R Z5643 u112 112),Z1294,Z1294⟩,⟨Z2278,Z6407,Z2278,Z2278⟩,⟨(R u127 Z3256 127),Z7170,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4907 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z5790,Z1496,Z1496⟩,⟨(R u113 Z2568 113),Z6570,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3521,Z7567,Z3521,Z3521⟩⟩,⟨⟨(R Z696 u46 46),(R Z5054 u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1815,(R Z6012 u68 68),Z1815,Z1815⟩,⟨(R u86 Z2789 86),(R Z6766 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3763,Z7846,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4502 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,(R (R Z5529 u90 90) u120 120),Z1037,Z1037⟩,⟨Z2109,(R Z6200 u82 82),Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z7029,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4827 u72 72) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1356,(R Z5677 u120 120),Z1356,Z1356⟩,⟨(R u110 Z2331 110),Z6450,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3272 63),(R Z7227 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z568,(R (R Z4969 u36 36) u90 90),Z568,Z568⟩,⟨(R Z1526 u22 22),(R Z5833 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2632 113),Z6620,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,Z7630,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z727 15),Z5132,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨(R u49 Z2927 49),(R Z6824 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5555 u90 90) u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨(R (R Z3202 u46 46) u58 58),Z7063,(R (R Z3202 u46 46) u58 58),(R (R Z3202 u46 46) u58 58)⟩⟩,⟨⟨Z406,(R (R (R Z4855 u72 72) u96 96) u112 112),Z406,Z406⟩,⟨Z1397,(R Z5723 u96 96),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6495,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z7254 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z610,Z5001,Z610,Z610⟩,⟨(R Z1630 u24 24),Z5915,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2688 84),Z6683,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3644,Z7664,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z749 79),(R Z5169 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1927 40),Z6092,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6885,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4749 u72 72),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1256,(R Z5599 u96 96),Z1256,Z1256⟩,⟨Z2238,Z6286,Z2238,Z2238⟩,⟨(R u63 Z3233 63),Z7118,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z4873 u72 72) u120 120),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5758 u36 36) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6535,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7350,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z647 79),(R Z5026 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1761,(R Z5978 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2739 113),(R Z6736 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3713,Z7724,Z3713,Z3713⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5460 u87 87) u96 96) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1969,Z6127,Z1969,Z1969⟩,⟨(R u127 Z3056 127),(R Z6909 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4375 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z5510 u90 90) u96 96),Z936,Z936⟩,⟨(R u40 Z2044 40),(R Z6174 u82 82),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u122 Z3110 122),Z6990,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4813 u72 72) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1302,(R (R Z5653 u36 36) u96 96),Z1302,Z1302⟩,⟨(R (R Z2291 u106 106) u112 112),Z6414,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7185 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4911 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1501,(R Z5803 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2573 113),Z6582,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,Z7575,Z3540,Z3540⟩⟩,⟨⟨(R u110 Z706 110),(R Z5102 u90 90),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1852,(R Z6024 u68 68),Z1852,Z1852⟩,⟨(R Z2800 u120 120),(R Z6783 u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4542 u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1057 86),(R (R Z5536 u90 90) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2131 u106 106),(R Z6210 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3154 127),(R Z7041 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4836 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z5698 u112 112),Z1369,Z1369⟩,⟨(R u110 Z2383 110),Z6458,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7233 u82 82),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z585,(R (R Z4976 u90 90) u120 120),Z585,Z585⟩,⟨(R u86 Z1546 86),(R (R Z5857 u112 112) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2636 113),Z6654,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,Z7637,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z732 15),Z5137,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1901,Z6062,Z1901,Z1901⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6831 u68 68),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4733 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R Z5572 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2210,Z6255,Z2210,Z2210⟩,⟨(R u122 Z3210 122),Z7097,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4859 u36 36) u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5730 u96 96),Z1404,Z1404⟩,⟨(R Z2477 u46 46),Z6502,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3372,(R Z7270 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R Z615 u68 68),(R Z5006 u96 96),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5943,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6713 u68 68),Z2700,Z2700⟩,⟨Z3661,Z7680,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z753 79),(R Z5188 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1934,(R Z6102 u82 82),Z1934,Z1934⟩,⟨(R u63 Z3019 63),Z6892,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4756 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1273,(R Z5606 u96 96),Z1273,Z1273⟩,⟨(R u42 Z2243 42),Z6306,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3239 63),Z7125,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z4879 u72 72) u112 112),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1455,(R (R Z5765 u36 36) u120 120),Z1455,Z1455⟩,⟨(R u113 Z2534 113),Z6540,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z7360,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R Z5033 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1788 u36 36),(R Z5986 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,(R Z6743 u68 68),Z2750,Z2750⟩,⟨Z3722,Z7743,Z3722,Z3722⟩⟩,⟨⟨Z811,(R (R Z5477 u87 87) u112 112),Z811,Z811⟩,⟨(R u40 Z1978 40),Z6132,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3063 127),Z6919,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5495 u87 87) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),Z6148,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3092 u58 58),Z6968,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4764 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R Z5621 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,Z6326,Z2252,Z2252⟩,⟨(R u127 Z3249 127),Z7135,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4892 u72 72),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1470,(R (R Z5779 u36 36) u112 112),Z1470,Z1470⟩,⟨Z2541,Z6552,Z2541,Z2541⟩,⟨Z3493,Z7431,Z3493,Z3493⟩⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨Z1799,(R Z5994 u68 68),Z1799,Z1799⟩,⟨Z2774,(R (R Z6752 u68 68) u82 82),Z2774,Z2774⟩,⟨Z3739,Z7760,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4410 u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R Z5519 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z6188 u82 82),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3117,Z7006,Z3117,Z3117⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4818 u72 72) u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1314 u58 58),(R (R Z5660 u96 96) u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R Z2317 u46 46),Z6428,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3265 63),(R Z7199 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4960 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5813 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6596,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,Z7586,Z3563,Z3563⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5111 u90 90) u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1868 u68 68),(R Z6035 u82 82),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u127 Z2849 127),(R Z6815 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4606 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5541 u90 90) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2140 42),(R Z6223 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3166 127),(R Z7050 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4846 u72 72) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R (R (R Z5713 u36 36) u96 96) u112 112),Z1388,Z1388⟩,⟨(R (R u110 (R Z2397 u106 106) 110) u112 112),Z6474,(R (R u110 (R Z2397 u106 106) 110) u112 112),(R (R u110 (R Z2397 u106 106) 110) u112 112)⟩,⟨Z3321,(R Z7242 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z591,Z4983,Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6666,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,Z7644,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),(R Z5147 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1918,Z6070,Z1918,Z1918⟩,⟨(R u113 Z2956 113),(R Z6843 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩,⟨⟨⟨Z146,(R (R Z4741 u36 36) u72 72),Z146,Z146⟩,⟨Z1236,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1236,Z1236⟩,⟨Z2219,Z6264,Z2219,Z2219⟩,⟨(R u110 Z3217 110),Z7108,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1418 u20 20),(R (R (R Z5747 u96 96) u112 112) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2517 49),Z6516,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3397,Z7321,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z620 15),(R Z5015 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5959 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2718 49),(R Z6721 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3690,Z7694,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5422 u87 87) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z1955 110),Z6112,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z3035 63),Z6899,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z3959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4174 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5500 u87 87) u120 120),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2029,Z6159,Z2029,Z2029⟩,⟨(R Z3097 u58 58),Z6979,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4801 u72 72) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1290,Z5630,Z1290,Z1290⟩,⟨Z2261,Z6342,Z2261,Z2261⟩,⟨(R u127 Z3253 127),Z7161,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4900 u72 72) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1490,(R (R Z5785 u36 36) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z6562,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7448,Z3505,Z3505⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5051 u112 112) u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1812,(R Z6006 u68 68),Z1812,Z1812⟩,⟨(R Z2778 u22 22),(R (R Z6759 u68 68) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3759,Z7809,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4478,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5523 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u42 Z2086 42),(R Z6195 u82 82),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3128 63),Z7014,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1345,(R (R Z5669 u36 36) u120 120),Z1345,Z1345⟩,⟨(R u110 Z2327 110),Z6440,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3269 63),(R Z7222 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4966 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,(R Z5825 u120 120),Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6612,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,Z7595,Z3579,Z3579⟩⟩,⟨⟨(R u110 Z717 110),(R Z5116 u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1887,Z6042,Z1887,Z1887⟩,⟨(R u40 Z2871 40),(R Z6820 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4637 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6234,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R Z3199 u58 58),Z7057,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4851 u72 72) u96 96),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1393,(R Z5719 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6486,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R Z7249 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z603,Z4989,Z603,Z603⟩,⟨(R Z1627 u24 24),Z5882,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6679,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3639,Z7650,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z746 79),(R Z5161 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z6084,Z1923,Z1923⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6869 u68 68),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4746 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1247,(R (R Z5585 u90 90) u120 120),Z1247,Z1247⟩,⟨Z2230,Z6276,Z2230,Z2230⟩,⟨(R u122 (R u110 Z3222 110) 122),Z7113,(R u122 (R u110 Z3222 110) 122),(R u122 (R u110 Z3222 110) 122)⟩⟩,⟨⟨Z459,(R Z4870 u72 72),Z459,Z459⟩,⟨(R u84 Z1429 84),(R (R Z5751 u96 96) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2526 113),Z6527,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7338,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R Z5020 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1750,(R Z5966 u68 68),Z1750,Z1750⟩,⟨(R u113 Z2732 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3707,Z7709,Z3707,Z3707⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5450 u87 87) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 Z1959 110),Z6123,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u127 Z3049 127),(R Z6906 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4355 u87 87) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5506 u87 87) u120 120),Z917,Z917⟩,⟨(R u40 Z2038 40),Z6164,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3107,Z6986,Z3107,Z3107⟩⟩,⟨⟨Z247,(R (R (R Z4810 u72 72) u87 87) u120 120),Z247,Z247⟩,⟨Z1296,(R (R Z5647 u112 112) u120 120),Z1296,Z1296⟩,⟨Z2288,Z6408,Z2288,Z2288⟩,⟨(R u127 Z3257 127),(R Z7177 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4908,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R Z5792 u112 112),Z1497,Z1497⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6572,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3524,Z7568,Z3524,Z3524⟩⟩,⟨⟨(R Z697 u46 46),(R Z5055 u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1817,(R Z6018 u68 68),Z1817,Z1817⟩,⟨(R u86 Z2797 86),(R Z6767 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4518 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5531 u90 90),Z1038,Z1038⟩,⟨Z2121,(R Z6202 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3151 127),Z7034,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4828 u36 36) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1357,(R Z5683 u112 112),Z1357,Z1357⟩,⟨Z2338,Z6452,Z2338,Z2338⟩,⟨(R u63 Z3273 63),(R Z7228 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R Z4970 u90 90),Z579,Z579⟩,⟨(R u86 Z1534 86),(R Z5834 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2633 113),Z6622,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3601,Z7633,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z728 15),(R Z5134 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,Z6058,Z1896,Z1896⟩,⟨(R u49 Z2932 49),(R Z6826 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4694 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1141,(R (R Z5556 u90 90) u120 120),Z1141,Z1141⟩,⟨Z2191,Z6248,Z2191,Z2191⟩,⟨(R (R Z3203 u46 46) u58 58),Z7066,(R (R Z3203 u46 46) u58 58),(R (R Z3203 u46 46) u58 58)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R Z5724 u96 96),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,(R Z7255 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z5002 u36 36) u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1631 u24 24),Z5918,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2689 84),Z6684,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3645,Z7665,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z750 79),(R Z5179 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1928 40),Z6094,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6889,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R Z4750 u72 72),Z194,Z194⟩,⟨Z1257,(R Z5600 u96 96),Z1257,Z1257⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨(R u63 Z3235 63),Z7119,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z471,(R Z4874 u72 72),Z471,Z471⟩,⟨Z1447,(R Z5759 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z7351,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z648 79),Z5027,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R Z5980 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2743 113),(R Z6737 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3715,Z7725,Z3715,Z3715⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 Z1970 110),Z6128,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z3057 127),(R Z6912 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4379 u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5511 u36 36) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2045 40),(R Z6176 u82 82),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u122 Z3111 122),Z6993,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z269,(R (R Z4814 u72 72) u90 90),Z269,Z269⟩,⟨Z1305,(R Z5654 u96 96),Z1305,Z1305⟩,⟨(R Z2292 u106 106),Z6416,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3261 127),(R Z7186 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4917 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1503,(R Z5804 u120 120),Z1503,Z1503⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6584,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3542,Z7576,Z3542,Z3542⟩⟩,⟨⟨(R u110 Z707 110),(R Z5103 u90 90),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1858,Z6030,Z1858,Z1858⟩,⟨Z2806,(R Z6806 u68 68),Z2806,Z2806⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4570 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1058 86),(R (R Z5537 u90 90) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2133 u106 106),(R Z6212 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7042 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4838 u72 72) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1370,(R Z5699 u120 120),Z1370,Z1370⟩,⟨(R u110 Z2384 110),Z6460,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3317,(R Z7235 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z586,(R Z4977 u90 90),Z586,Z586⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5858 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2645,Z6656,Z2645,Z2645⟩,⟨Z3615,Z7638,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5138 u36 36) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1907,Z6063,Z1907,Z1907⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6834 u68 68),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4736 u72 72) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R (R Z5573 u90 90) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2211,Z6256,Z2211,Z2211⟩,⟨(R u110 Z3213 110),Z7102,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4860 u36 36) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5739 u96 96) u112 112),Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z6504,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z7278 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z5008 u96 96) u112 112),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5947,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3663,Z7685,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z754 79),(R Z5189 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1936 40),(R Z6104 u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z3023 63),Z6893,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4757 u72 72) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1277,(R (R Z5613 u36 36) u112 112),Z1277,Z1277⟩,⟨(R u42 Z2245 42),Z6310,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3241 63),Z7126,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4880 u72 72) u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1456,(R Z5766 u36 36),Z1456,Z1456⟩,⟨(R u113 Z2536 113),Z6546,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,Z7365,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),Z5034,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1789 u36 36),(R Z5987 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R Z6745 u68 68),Z2753,Z2753⟩,⟨Z3733,Z7745,Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5478 u87 87) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,Z6134,Z2015,Z2015⟩,⟨Z3068,Z6921,Z3068,Z3068⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4146 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5496 u87 87) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),Z6150,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3093 u58 58),Z6972,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4765 u72 72) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),Z5623,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2254 42),Z6330,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3250 127),Z7143,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4895 u72 72) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1471,(R (R Z5780 u36 36) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z6558,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z7441,Z3495,Z3495⟩⟩,⟨⟨Z683,Z5046,Z683,Z683⟩,⟨Z1800,(R Z5996 u68 68),Z1800,Z1800⟩,⟨(R Z2775 u22 22),(R (R Z6753 u68 68) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3741,Z7761,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4411 u90 90) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5520 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6190 u82 82),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3122,Z7007,Z3122,Z3122⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4820 u72 72) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1341,(R Z5661 u96 96),Z1341,Z1341⟩,⟨(R Z2318 u46 46),Z6430,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3266 63),(R Z7215 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4962 u87 87) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,(R Z5814 u120 120),Z1512,Z1512⟩,⟨(R u49 Z2609 49),Z6607,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3566,Z7588,Z3566,Z3566⟩⟩,⟨⟨Z714,(R (R Z5112 u90 90) u120 120),Z714,Z714⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6036 u82 82),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6816 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4610 u120 120),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5542 u36 36) u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2145 42),(R Z6224 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3177,(R Z7051 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4847 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1389,Z1389⟩,⟨(R (R u110 Z2398 110) u112 112),Z6476,(R (R u110 Z2398 110) u112 112),(R (R u110 Z2398 110) u112 112)⟩,⟨Z3322,(R Z7243 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z594,Z4985,Z594,Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5869 u112 112) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6667,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3632,Z7646,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5153 u36 36) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1919,Z6078,Z1919,Z1919⟩,⟨(R u113 Z2958 113),(R Z6845 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩,⟨⟨⟨Z152,(R Z4742 u72 72),Z152,Z152⟩,⟨Z1239,(R (R Z5582 u90 90) u112 112),Z1239,Z1239⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R u110 Z3219 110),Z7109,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4866 u36 36) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1419 u20 20),(R (R Z5748 u96 96) u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2518 49),Z6522,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z7322,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5017 u36 36) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z5960 u68 68),Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z6722 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,Z7695,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5427 u87 87) u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,Z6118,Z1956,Z1956⟩,⟨(R u63 Z3036 63),(R Z6902 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4178 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5503 u87 87) u112 112) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2032 40),Z6160,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u122 Z3099 122),Z6980,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1291,(R Z5639 u112 112),Z1291,Z1291⟩,⟨Z2276,Z6404,Z2276,Z2276⟩,⟨(R u127 Z3254 127),Z7164,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4901 u72 72) u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1494,(R (R Z5786 u36 36) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z6563,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,Z7450,Z3506,Z3506⟩⟩,⟨⟨(R Z694 u46 46),(R Z5052 u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1813,(R Z6008 u68 68),Z1813,Z1813⟩,⟨(R Z2779 u22 22),(R (R Z6761 u68 68) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3760,Z7810,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4494,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z5526 u90 90),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u42 Z2089 42),(R Z6196 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3137 63),Z7024,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z291,(R (R Z4824 u72 72) u90 90),Z291,Z291⟩,⟨Z1349,(R Z5671 u36 36),Z1349,Z1349⟩,⟨(R u110 Z2329 110),Z6442,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3270 63),(R Z7224 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z562,(R Z4967 u90 90),Z562,Z562⟩,⟨(R Z1524 u22 22),(R Z5828 u112 112),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2623 113),Z6618,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3585,Z7603,Z3585,Z3585⟩⟩,⟨⟨Z718,(R Z5127 u96 96),Z718,Z718⟩,⟨Z1892,Z6050,Z1892,Z1892⟩,⟨(R u40 Z2876 40),(R Z6821 u68 68),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4678 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5550 u36 36) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6242,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R Z3200 u46 46) u58 58),Z7058,(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4853 u72 72) u96 96),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1394,(R (R Z5721 u96 96) u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6488,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7251 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z604,Z4990,Z604,Z604⟩,⟨(R Z1628 u24 24),Z5883,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),Z6680,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3641,Z7655,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z747 79),(R Z5162 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1924,Z6090,Z1924,Z1924⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6881 u68 68),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4747 u72 72) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1248,Z5589,Z1248,Z1248⟩,⟨Z2236,Z6282,Z2236,Z2236⟩,⟨(R u110 Z3223 110),Z7115,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4871 u72 72),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1430,(R Z5753 u36 36),Z1430,Z1430⟩,⟨(R u113 Z2527 113),Z6528,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7343,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z645 79),Z5023,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1751,(R Z5968 u68 68),Z1751,Z1751⟩,⟨(R u113 Z2733 113),(R Z6732 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3708,Z7710,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5451 u87 87) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 Z1967 110),Z6124,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u127 Z3050 127),(R Z6907 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4358 u87 87) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5507 u87 87) u120 120),Z934,Z934⟩,⟨(R u40 Z2039 40),(R Z6170 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u122 Z3108 122),Z6987,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z258,(R (R Z4811 u72 72) u87 87),Z258,Z258⟩,⟨Z1299,(R Z5648 u112 112),Z1299,Z1299⟩,⟨(R (R Z2289 u106 106) u112 112),Z6410,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R Z7178 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4909,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R Z5793 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z6578,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,Z7569,Z3536,Z3536⟩⟩,⟨⟨Z702,(R (R Z5098 u87 87) u112 112),Z702,Z702⟩,⟨Z1846,(R Z6020 u68 68),Z1846,Z1846⟩,⟨(R u86 Z2798 86),(R Z6781 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4530 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5532 u36 36) u90 90) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R Z6203 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z7037 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R Z4832 u72 72),Z300,Z300⟩,⟨Z1364,(R Z5684 u120 120),Z1364,Z1364⟩,⟨Z2347,Z6454,Z2347,Z2347⟩,⟨(R u63 Z3274 63),(R Z7229 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z580,(R Z4973 u90 90),Z580,Z580⟩,⟨(R u86 Z1535 86),(R Z5835 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),Z6623,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3602,Z7634,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z730 15),(R Z5135 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1899,Z6059,Z1899,Z1899⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6827 u68 68),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4710 u112 112) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z5562 u90 90) u112 112),Z1142,Z1142⟩,⟨Z2203,Z6250,Z2203,Z2203⟩,⟨(R u122 Z3208 122),Z7070,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4857 u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R (R Z5728 u96 96) u112 112),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6498,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R Z7267 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z613 u68 68),(R Z5003 u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5931,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),Z6702,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3649,Z7673,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z751 79),Z5181,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,Z6095,Z1930,Z1930⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6890,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4753 u72 72) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,(R (R Z5604 u96 96) u112 112),Z1259,Z1259⟩,⟨Z2241,Z6298,Z2241,Z2241⟩,⟨(R u63 Z3237 63),Z7120,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4877 u72 72),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1452,(R Z5762 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6538,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7354,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z656 79),Z5031,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u106 106),(R Z5982 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2744 113),(R Z6738 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,Z7730,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5469 u36 36) u87 87) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1973 u104 104),Z6130,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6914 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4401 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z5512 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2046 40),(R Z6182 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u122 Z3112 122),Z6996,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4815 u72 72) u90 90) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1311 u58 58),(R Z5657 u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6418,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3262 127),(R Z7190 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4918 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1504,Z5805,Z1504,Z1504⟩,⟨Z2594,Z6590,Z2594,Z2594⟩,⟨Z3543,Z7578,Z3543,Z3543⟩⟩,⟨⟨Z708,(R (R Z5104 u90 90) u96 96),Z708,Z708⟩,⟨(R Z1865 u104 104),Z6031,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6807 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4574 u36 36) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2134 u106 106),(R Z6214 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7043 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4839 u36 36) u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1371,Z5700,Z1371,Z1371⟩,⟨(R u110 Z2394 110),Z6462,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3318,(R Z7236 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z587,(R Z4978 u90 90),Z587,Z587⟩,⟨Z1553,(R Z5859 u112 112),Z1553,Z1553⟩,⟨Z2647,Z6662,Z2647,Z2647⟩,⟨Z3616,Z7640,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z735 15),(R Z5142 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z6064,Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R Z6836 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4737 u72 72) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R (R Z5574 u90 90) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨(R u122 Z3214 122),Z7104,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4862 u36 36) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R Z5741 u96 96),Z1407,Z1407⟩,⟨(R u49 Z2510 49),Z6510,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z7284 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z5009 u96 96) u120 120),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6718 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,Z7689,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5418 u87 87) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1937 40),Z6106,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z3024 63),Z6895,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4758 u36 36) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R (R Z5614 u36 36) u120 120),Z1280,Z1280⟩,⟨(R u42 Z2246 42),Z6312,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3242 63),Z7129,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z480,(R Z4881 u72 72),Z480,Z480⟩,⟨Z1464,(R (R Z5775 u36 36) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z6547,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z7375,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),Z5035,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,(R Z5988 u68 68),Z1796,Z1796⟩,⟨Z2755,(R Z6746 u68 68),Z2755,Z2755⟩,⟨Z3735,Z7746,Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5479 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨Z3071,Z6922,Z3071,Z3071⟩,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28188 ok28188)
