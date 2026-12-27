import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s25929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939760668) (lf 7674728331454972461094) (lf 57349)) (node (lf 22542605918217) (lf 1080987063388209176) (lf 22542605918217) (lf 22542605918217)) (node (lf 7852433429) (lf 136354475212896) (lf 7852433429) (lf 7852433429)) (node (lf 16846250203) (lf 1004418178912763974) (lf 16846250203) (lf 16846250203))) (node (node (lf 756683911430455428) (lf 16644333688) (lf 7748515317645549535288) (lf 756683911430455428)) (node (lf 1515669) (lf 819747495050919976) (lf 1515669) (lf 1515669)) (node (lf 68725987057741) (lf 1004384089891045384) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293461) (lf 6789149491433807593480) (lf 3293461) (lf 3293461))) (node (node (lf 1543675923) (lf 783705508321542160) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 117659421818926) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 81370236092436) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 120952453464076) (lf 3293511) (lf 3293511))) (node (node (lf 778273) (lf 92362869375000) (lf 778273) (lf 778273)) (node (lf 114912858267791) (lf 622656) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 105014501474342) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3416479) (lf 8117450179329202356244) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 1116999921649516590) (lf 909824986230177840) (lf 1204363)) (node (lf 57727649128457) (lf 927837185984806940) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839052823) (lf 1008923970718318668) (lf 5839052823) (lf 5839052823)) (node (lf 2105535) (lf 122609103437898) (lf 2105535) (lf 2105535))) (node (node (lf 42333143965709) (lf 1117009268907638868) (lf 8117477227315245695044) (lf 42333143965709)) (node (lf 7010591510958326464662) (lf 92367298756648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 936823495659749384) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 74774575710216) (lf 3227941) (lf 3227941))) (node (node (lf 15944596496403) (lf 1008885487811117072) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027736550504854511682) (lf 9150666020136072118318) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108807751488355205487820840) (lf 1044957719029415956) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162451) (lf 990899676335603724) (lf 3162451) (lf 3162451))) (node (node (lf 1564815) (lf 95665833492504) (lf 1564815) (lf 1564815)) (node (lf 53331750395921) (lf 1008919572671742016) (lf 53331750395921) (lf 53331750395921)) (node (lf 8255332435) (lf 114354578513968) (lf 8255332435) (lf 8255332435)) (node (lf 756694357259911184) (lf 101158828195876) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 4630814725) (lf 117658683621434) (lf 945863679390810160) (lf 4630814725)) (node (lf 26941189349415) (lf 14227767324) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510256153) (lf 8855401038958056620110) (lf 6510256153) (lf 6510256153)) (node (lf 8658034785) (lf 127551134302303) (lf 8658034785) (lf 8658034785))) (node (node (lf 11745239183) (lf 79169132363792) (lf 8560280153176907939914) (lf 11745239183)) (node (lf 11511308765289750265880) (lf 8265105207707556298792) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 6375637004) (lf 843877) (lf 843877)) (node (lf 3277107) (lf 81366276538380) (lf 3277107) (lf 3277107))) (node (node (lf 5838659591) (lf 119856431841296) (lf 5838659591) (lf 5838659591)) (node (lf 99740291179273090748661770) (lf 117659958689846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 108864469516324) (lf 1925227) (lf 1925227)) (node (lf 3539291) (lf 81366679322644) (lf 3539291) (lf 3539291))) (node (node (lf 319523) (lf 113254932676632) (lf 319523) (lf 319523)) (node (lf 131956429430928) (lf 136347764326464) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147479) (lf 1044940128856637490) (lf 8121147479) (lf 8121147479)) (node (lf 1008913528579162128) (lf 945853783786012708) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 11208302727) (lf 136352529055808) (lf 1044956066809086000) (lf 11208302727)) (node (lf 62125695639569) (lf 1008922871206674460) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 8559955857719852957704) (lf 3326211) (lf 3326211))) (node (node (lf 44533509398537) (lf 6420223621556246741008) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564855) (lf 954858784151781422) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 111057050353676) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 127550328438796) (lf 3408193) (lf 3408193))) (node (node (lf 3959660571) (lf 9150548910053085855760) (lf 3959660571) (lf 3959660571)) (node (lf 51132727140421) (lf 524346) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 14966226980) (lf 7449927727) (lf 7449927727)) (node (lf 3375473) (lf 891794094777827348) (lf 3375473) (lf 3375473))) (node (node (lf 88859811120682653817520134) (lf 123151745384472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929188018558074372242) (lf 117661971955796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121032761) (lf 909834889686761540) (lf 8121032761) (lf 8121032761)) (node (lf 117658683621400) (lf 936859778536783908) (lf 117658683621400) (lf 117658683621400))))) (node (node (node (node (lf 155659) (lf 11275624488) (lf 7674755353052736733222) (lf 155659)) (node (lf 57727649128487) (lf 783718697226534940) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135043605) (lf 16644014200) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711438235534524508) (lf 108864469893190) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 92368641532038) (lf 116561319460940) (lf 7674737348549831868472) (lf 92368641532038)) (node (lf 31339772796951) (lf 8264961092519480180776) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995575837) (lf 1004393985495842824) (lf 51132995575837) (lf 51132995575837)) (node (lf 3391773) (lf 74770012258312) (lf 3391773) (lf 3391773))) (node (node (lf 5570224147) (lf 7600878292670588829712) (lf 5570224147) (lf 5570224147)) (node (lf 11953868503918561476612) (lf 136351119769646) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 882810540257738772) (lf 16040927463) (lf 16040927463)) (node (lf 3244363) (lf 882803388063301644) (lf 3244363) (lf 3244363))) (node (node (lf 86441664369572614215221262) (lf 1008898681950502936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092566125297862) (lf 14630469696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194345) (lf 107758515421226) (lf 16175194345) (lf 16175194345)) (node (lf 3359103) (lf 909808496374530068) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597587) (lf 100066497396790) (lf 1044932977064558640) (lf 1597587)) (node (lf 128104447402121) (lf 95665833492508) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553951430) (lf 1008926169741606988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023663) (lf 1004423677142073424) (lf 2023663) (lf 2023663))) (node (node (lf 9887797112474035109892) (lf 117660831416406) (lf 8560226106682844512324) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 117659019165736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 8560117987306438590472) (lf 3162407) (lf 3162407))) (node (node (lf 10182981044251920580612) (lf 79169937997840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217821735768159698950) (lf 100060658876470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 105014500835364) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293523) (lf 990900775847247884) (lf 3293523) (lf 3293523))) (node (node (lf 2214830105) (lf 100060658843672) (lf 2214830105) (lf 2214830105)) (node (lf 12396644407632502292496) (lf 1117009263874179136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846315731) (lf 115455096930352) (lf 16846315731) (lf 16846315731)) (node (lf 878301992559493136) (lf 107756703318052) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 107762072748165) (lf 10939760698) (lf 909835981346619440) (lf 107762072748165)) (node (lf 104465350049934) (lf 16107044892) (lf 104465350049934) (lf 104465350049934)) (node (lf 1549291054145634328) (lf 981897976786665550) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8657838145) (lf 828737101985054728) (lf 8657838145) (lf 8657838145))) (node (node (lf 11745222791) (lf 954842291477086224) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297257) (lf 8855446054063609479208) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 6375686156) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 909808493555515404) (lf 3424567) (lf 3424567))) (node (node (lf 12282159239) (lf 9664692240) (lf 12282159239) (lf 12282159239)) (node (lf 120410416439435) (lf 12214829110) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 111057050353700) (lf 1958123) (lf 1958123)) (node (lf 3473761) (lf 891794094777729044) (lf 3473761) (lf 3473761))) (node (node (lf 1466531) (lf 8322023448) (lf 1466531) (lf 1466531)) (node (lf 102157552558725185994768402) (lf 14630469708) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 882806688410271800) (lf 16712130791) (lf 16712130791)) (node (lf 89619862355984) (lf 909828284765110308) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 11208417415) (lf 1597516) (lf 7305739413381651562546) (lf 11208417415)) (node (lf 1466419) (lf 1117015860944044060) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 1080987064193646688) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 74770012209160) (lf 3293449) (lf 3293449))) (node (node (lf 82209907429036952849072140) (lf 8855193839290336739344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11806492703664705568816) (lf 1116988373153038382) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990819) (lf 122609505796108) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 882796790993436684) (lf 3522881) (lf 3522881))) (node (node (lf 14698111115) (lf 1008885489690476560) (lf 14698111115) (lf 14698111115)) (node (lf 12249052440094493458500) (lf 131948912050234) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175194319) (lf 860288695038050342) (lf 16175194319) (lf 16175194319)) (node (lf 3539313) (lf 990873288056373268) (lf 3539313) (lf 3539313))) (node (node (lf 100616656707719) (lf 963883575726948376) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241820755) (lf 136353669906516) (lf 6241820755) (lf 6241820755)) (node (lf 1153058410315186360) (lf 936856481008582724) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 123158389325848) (lf 1044949469739221028) (lf 123158389325848) (lf 123158389325848))))) (node (node (node (node (lf 1138821) (lf 11678277678) (lf 114354578391082) (lf 1138821)) (node (lf 31339370061861) (lf 92364077334556) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510330671253) (lf 1117005965339246668) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056831) (lf 936859779543466058) (lf 1056831) (lf 1056831))) (node (node (lf 5033271307) (lf 10939760716) (lf 8117477220718175928376) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 1008898681950650408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135155924) (lf 860285394489851912) (lf 123160135155924) (lf 123160135155924)) (node (lf 3522845) (lf 74774575661064) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 8855256889685120040976) (lf 12013707411) (lf 12013707411)) (node (lf 125358554259650) (lf 1116988373153185838) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 936853735786283028) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 891813885987192844) (lf 3408207) (lf 3408207))) (node (node (lf 1564833) (lf 95661404307480) (lf 1564833) (lf 1564833)) (node (lf 1712209) (lf 1015872) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 105015306240048) (lf 16175145169) (lf 16175145169)) (node (lf 3506559) (lf 990873289667346452) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409359877) (lf 927841589735833654) (lf 909828284765110320) (lf 1409359877)) (node (lf 127554691580040) (lf 136347495383068) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798001593970114710) (lf 1080987063388209228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 1044950569250971730) (lf 1958079) (lf 1958079))) (node (node (lf 3154255887) (lf 1117015863829921888) (lf 8560280149878373056580) (lf 3154255887)) (node (lf 66524816023607) (lf 136350717116456) (lf 66524816023607) (lf 66524816023607)) (node (lf 8657838173) (lf 74774575833096) (lf 8657838173) (lf 8657838173)) (node (lf 3309867) (lf 882780301540491272) (lf 3309867) (lf 3309867))) (node (node (lf 14295408773) (lf 1008885487811166224) (lf 14295408773) (lf 14295408773)) (node (lf 963883583311200390) (lf 100060658925622) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 4228251684) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277145) (lf 1044946171204288524) (lf 3277145) (lf 3277145))) (node (node (lf 2214797329) (lf 4295442456) (lf 2214797329) (lf 2214797329)) (node (lf 123709085573265) (lf 117656066375744) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 127556167467056) (lf 68727597867093) (lf 68727597867093)) (node (lf 107212047908880) (lf 115454224236580) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 2617368583) (lf 10939367488) (lf 990902974870536240) (lf 2617368583)) (node (lf 35737416622121) (lf 116553870311452) (lf 35737416622121) (lf 35737416622121)) (node (lf 67626206978123) (lf 8043744303011894837332) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303889133792) (lf 6124985639985762959368) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 9346855575561) (lf 1080943082922508304) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949035) (lf 819750793988456494) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 105015708942348) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 97859890610188) (lf 3277113) (lf 3277113))) (node (node (lf 1677910037) (lf 7896134284241535614992) (lf 1677910037) (lf 1677910037)) (node (lf 1053955576127045770) (lf 1008906378532192310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 747678905225494548) (lf 3162467) (lf 3162467))) (node (node (lf 10773348921001831055364) (lf 14362001432) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092925651) (lf 1015884) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 936849883938816056) (lf 16577880247) (lf 16577880247)) (node (lf 10939269144) (lf 101162854842404) (lf 10939269144) (lf 10939269144)))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 7748515314347014651954) (lf 22541666230281)) (node (lf 12282388627) (lf 783718698031890472) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 107764958093380) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 891787497707962376) (lf 3293453) (lf 3293453))) (node (node (lf 114909770817673) (lf 95667175669776) (lf 114909770817673) (lf 114909770817673)) (node (lf 1597507) (lf 963865983540789294) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 120952655151116) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 990883183660941324) (lf 3227973) (lf 3227973))) (node (node (lf 51129237020685) (lf 3892543512) (lf 51129237020685) (lf 51129237020685)) (node (lf 61028197556295) (lf 13825065018) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 1004411579695415334) (lf 16040911055) (lf 16040911055)) (node (lf 3309941) (lf 7305739396888977145876) (lf 3309941) (lf 3309941))) (node (node (lf 6715398561535624495238) (lf 1117005965339246616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158341) (lf 131955757547606) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200363192) (lf 990899676537126980) (lf 140754200363192) (lf 140754200363192)) (node (lf 10939219996) (lf 882796790993518630) (lf 10939219996) (lf 10939219996))))) (node (node (node (node (lf 1138823) (lf 927837191689322542) (lf 1044942872669356074) (lf 1138823)) (node (lf 57728185999397) (lf 1080956277062172700) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960574849172) (lf 1008922871206674508) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105595) (lf 1044946177043005514) (lf 2105595) (lf 2105595))) (node (node (lf 111061010333835) (lf 1117005970372755534) (lf 945857084602859576) (lf 111061010333835)) (node (lf 101717107957911) (lf 963862685005905960) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034196180) (lf 1004411577682149384) (lf 15034196180) (lf 15034196180)) (node (lf 3490079) (lf 909801896485978120) (lf 3490079) (lf 3490079))) (node (node (lf 12013756563) (lf 9664151568) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276495052932) (lf 8855401021365870575662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 990873288258060308) (lf 15503777959) (lf 15503777959)) (node (lf 3211601) (lf 1044936275599491084) (lf 3211601) (lf 3211601))) (node (node (lf 1564827) (lf 927837185984806936) (lf 1564827) (lf 1564827)) (node (lf 62128917192783) (lf 131948912148544) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 108858027065392) (lf 7986913395) (lf 7986913395)) (node (lf 10939367491) (lf 882796790993436708) (lf 10939367491) (lf 10939367491)))) (node (node (node (lf 2483134469) (lf 10939269178) (lf 101162854842416) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 131948912050204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120967255) (lf 131949717749836) (lf 8120967255) (lf 8120967255)) (node (lf 8658067569) (lf 1044957723861254236) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301723143) (lf 79166716444688) (lf 8117504252211544850506) (lf 5301723143)) (node (lf 35737953443865) (lf 1080956277062467624) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564942032) (lf 105013292728332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178801) (lf 8560226073697495678984) (lf 3178801) (lf 3178801))) (node (node (lf 1677910023) (lf 9664299024) (lf 1677910023) (lf 1677910023)) (node (lf 1663051) (lf 100063880151094) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 105015708942372) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391835) (lf 114356994572300) (lf 3391835) (lf 3391835))) (node (node (lf 6509830161) (lf 136347495383064) (lf 6509830161) (lf 6509830161)) (node (lf 123159329751184) (lf 1117015860944044096) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724918087124272316500) (lf 882810542271004722) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 927831143100301328) (lf 828760191729549348) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 4765048839) (lf 119857706909760) (lf 990906273405468720) (lf 4765048839)) (node (lf 62126769446959) (lf 131948912148508) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357895706) (lf 9150593983432754987092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675))) (node (node (lf 26939175837705) (lf 79169132396560) (lf 26939175837705) (lf 26939175837705)) (node (lf 532543) (lf 9150404811357684154414) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 122608700391436) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 111055640756236) (lf 3440955) (lf 3440955))) (node (node (lf 2214797321) (lf 927820696397660176) (lf 2214797321) (lf 2214797321)) (node (lf 44535388921869) (lf 8855392018564662329398) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 127556167467044) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 1044916484390076436) (lf 3211625) (lf 3211625))) (node (node (lf 56628540203047) (lf 1015832) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361377491) (lf 123159127523406) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 101162855161912) (lf 2039929) (lf 2039929)) (node (lf 5100560408) (lf 990899676335603748) (lf 5100560408) (lf 5100560408)))) (node (node (node (lf 9740061028098951421958) (lf 15033983072) (lf 945853786067976242) (lf 9740061028098951421958)) (node (lf 1089971177395601554) (lf 7600842277067709333544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605901) (lf 74773166129160) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490065) (lf 990866690986508296) (lf 3490065) (lf 3490065))) (node (node (lf 114359947894926) (lf 7895990169053459496976) (lf 114359947894926) (lf 114359947894926)) (node (lf 680003) (lf 95665833639982) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 127558314950668) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 107756703318028) (lf 3162439) (lf 3162439))) (node (node (lf 10478164980977407000588) (lf 123151744991256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912858300615) (lf 1080983764853276730) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 1004418176765280294) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 1008923970718318616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852499029) (lf 131956025983066) (lf 7852499029) (lf 7852499029)) (node (lf 8389615707) (lf 1044957722250641476) (lf 8389615707) (lf 8389615707)) (node (lf 10939367452) (lf 7231952430489609371686) (lf 10939367452) (lf 10939367452)))))) (node (node (node (node (node (lf 155653) (lf 783718705078321192) (lf 8560172046994641551398) (lf 155653)) (node (lf 57727112241189) (lf 1117015860944044056) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045637) (lf 15033401440) (lf 64327672045637) (lf 64327672045637)) (node (lf 138004951548122) (lf 1004423676470984774) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 79174032212100) (lf 16644595832) (lf 8117450199120411656248) (lf 79174032212100)) (node (lf 12349489300) (lf 819747495453573160) (lf 12349489300) (lf 12349489300)) (node (lf 53332555702301) (lf 105012487553032) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326229) (lf 7674593206973476683784) (lf 3326229) (lf 3326229))) (node (node (lf 1812111379) (lf 819734300911386640) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 119858445107246) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 860278798225293332) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 127550328537100) (lf 3342663) (lf 3342663))) (node (node (lf 221199) (lf 92363272028184) (lf 221199) (lf 221199)) (node (lf 131405666967695) (lf 13825065024) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323012656) (lf 91267250511910) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3473789) (lf 8560172037099036901396) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335435) (lf 95668451377198) (lf 936846584397054000) (lf 1335435)) (node (lf 57728185999369) (lf 1008901980485435420) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116164807) (lf 1080981565829988428) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056439) (lf 945870277333106768) (lf 2056439) (lf 2056439))) (node (node (lf 42333143932933) (lf 981902379597906006) (lf 8560199085085080240196) (lf 42333143932933)) (node (lf 9076653869361651925158) (lf 11274911784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 7231952413996934955016) (lf 3260709) (lf 3260709))) (node (node (lf 15944596496389) (lf 1116971880478621712) (lf 15944596496389) (lf 15944596496389)) (node (lf 12027664488512300269574) (lf 1080959576402952238) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 105013293514772) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195219) (lf 1044942872669356044) (lf 3195219) (lf 3195219))) (node (node (lf 1826959) (lf 100059450884120) (lf 1826959) (lf 1826959)) (node (lf 62127843418129) (lf 1117005965339246656) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 114362027737136) (lf 7718199347) (lf 7718199347)) (node (lf 783715955024183312) (lf 107756703268900) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 10000343173) (lf 123156241842234) (lf 990899676335603760) (lf 10000343173)) (node (lf 26941189349391) (lf 14362001436) (lf 26941189349391) (lf 26941189349391)) (node (lf 8120868889) (lf 9150548944137946316878) (lf 8120868889) (lf 8120868889)) (node (lf 8658034753) (lf 666607512983797768) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892722831) (lf 9663873040) (lf 990907374527807570) (lf 13892722831)) (node (lf 11511308769138242289688) (lf 963862687556223016) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 876645) (lf 105014500835340) (lf 876645) (lf 876645)) (node (lf 3309875) (lf 81367081844748) (lf 3309875) (lf 3309875))) (node (node (lf 5838921751) (lf 123154966773776) (lf 5838921751) (lf 5838921751)) (node (lf 99740291233316286277107722) (lf 123157516910646) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960491) (lf 108858027065380) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 81367081975828) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 123151745286168) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 13825065036) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 105015306780722) (lf 8121147447) (lf 8121147447)) (node (lf 1080953530431176720) (lf 97864319909924) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 13355786375) (lf 10939760704) (lf 120954064437296) (lf 13355786375)) (node (lf 62126769446929) (lf 116556554731548) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510733373595) (lf 1080981566635507798) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424519) (lf 666607519426314248) (lf 3424519) (lf 3424519))) (node (node (lf 82208726765350394861289480) (lf 756683906530738192) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564847) (lf 963865983540740142) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 122609103093772) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 7784923148) (lf 3440961) (lf 3440961))) (node (node (lf 6107144219) (lf 963849493416689680) (lf 6107144219) (lf 6107144219)) (node (lf 44535388872717) (lf 5100798010) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 105014500917286) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 909808493555744788) (lf 3457393) (lf 3457393))) (node (node (lf 100617059377319) (lf 131948912148504) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206032956583854226) (lf 119860995244116) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775456441) (lf 909834883244310596) (lf 136905775456441) (lf 136905775456441)) (node (lf 117660831105048) (lf 990902974870536228) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 286739) (lf 92369916100648) (lf 101158828245034) (lf 286739)) (node (lf 31338833174537) (lf 92362869375004) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510330785989) (lf 954876376337989708) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056887) (lf 108859436556358) (lf 1056887) (lf 1056887))) (node (node (lf 92368641532036) (lf 117658683621452) (lf 8117459206319666413624) (lf 92368641532036)) (node (lf 30239992635415) (lf 9150404808059149271080) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 105012487602184) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440925) (lf 891787497708011528) (lf 3440925) (lf 3440925))) (node (node (lf 5570453523) (lf 7822239221555506102288) (lf 5570453523) (lf 5570453523)) (node (lf 11953940561512599404548) (lf 11677958190) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 891817739512496148) (lf 16577798375) (lf 16577798375)) (node (lf 3342667) (lf 990889780730806284) (lf 3342667) (lf 3342667))) (node (node (lf 1319067) (lf 1116985074618007576) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297806) (lf 15033172032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 122610311200810) (lf 16175194321) (lf 16175194321)) (node (lf 3383707) (lf 936830094138802196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 107214598045750) (lf 97864319909936) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 12214255644) (lf 128105521160329) (lf 128105521160329)) (node (lf 999917328870719638) (lf 1080983764853276748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023647) (lf 1044949469739343952) (lf 2023647) (lf 2023647))) (node (node (lf 1171471) (lf 1008926176385433690) (lf 936856482417868868) (lf 1171471)) (node (lf 1515577) (lf 119858042454056) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 1044940126038065160) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 828737106011947016) (lf 3211559) (lf 3211559))) (node (node (lf 10182981046450943836164) (lf 927820693310537744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 127008023109831) (lf 1080963973643714614) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 122606686879780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342675) (lf 936859778536783884) (lf 3342675) (lf 3342675))) (node (node (lf 2214830097) (lf 1008906378532012056) (lf 2214830097) (lf 2214830097)) (node (lf 12396716473473078771728) (lf 116556554731584) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315699) (lf 120959097602096) (lf 16846315699) (lf 16846315699)) (node (lf 89619861815312) (lf 108856349163556) (lf 89619861815312) (lf 89619861815312)))) (node (node (node (lf 1105927) (lf 1335360) (lf 990900775847247920) (lf 1105927)) (node (lf 130854635823270) (lf 16643981340) (lf 130854635823270) (lf 130854635823270)) (node (lf 1549304248956272664) (lf 9150593980134220103758) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 17249018097) (lf 909801896485683208) (lf 17249018097) (lf 17249018097))) (node (node (lf 13892706439) (lf 963849490866044944) (lf 13892706439) (lf 13892706439)) (node (lf 16711622825) (lf 9150593959243499175976) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 12818186252) (lf 942187) (lf 942187)) (node (lf 3506487) (lf 81371645247500) (lf 3506487) (lf 3506487))) (node (node (lf 14429642887) (lf 963849490866470928) (lf 14429642887) (lf 14429642887)) (node (lf 129206509461643) (lf 954863182198439990) (lf 129206509461643) (lf 129206509461643)) (node (lf 2056427) (lf 114362027737124) (lf 2056427) (lf 2056427)) (node (lf 3490145) (lf 990873288056274964) (lf 3490145) (lf 3490145))) (node (node (lf 1315073083908046852) (lf 622616) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438002440724053245970) (lf 15033172044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 891817741928415288) (lf 16712130775) (lf 16712130775)) (node (lf 107212048400400) (lf 936849882931986468) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 13355901063) (lf 13826023502) (lf 7748461271151486107698) (lf 13355901063)) (node (lf 32439284424723) (lf 1117024657037197340) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 1117015861212676192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 801715503818375176) (lf 3326217) (lf 3326217))) (node (node (lf 82209907429036952849072136) (lf 6715398548333900709904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11806492703664705568800) (lf 95665833590830) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 115461539381260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 891803990382395404) (lf 3547567) (lf 3547567))) (node (node (lf 119857170497674) (lf 9150666003643397701648) (lf 119857170497674) (lf 119857170497674)) (node (lf 12249052440094493409292) (lf 136347495432250) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194287) (lf 1004403883113906214) (lf 16175194287) (lf 16175194287)) (node (lf 3178869) (lf 1044916484390125588) (lf 3178869) (lf 3178869))) (node (node (lf 127005875314855) (lf 981897974504865816) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704933445) (lf 14228095060) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 945863686705791044) (lf 140754200477880) (lf 140754200477880)) (node (lf 136352529055768) (lf 127551134302244) (lf 136352529055768) (lf 136352529055768))))) (node (node (node (node (lf 1204357) (lf 13087653934) (lf 127550328537130) (lf 1204357)) (node (lf 26940786647049) (lf 963862685005709340) (lf 26940786647049) (lf 26940786647049)) (node (lf 120960574963908) (lf 113258019799116) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007727) (lf 1004417079669555274) (lf 1007727) (lf 1007727))) (node (node (lf 5033517067) (lf 1008919577168183374) (lf 8117504242315940200504) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 92367298707496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155924) (lf 860288693024784392) (lf 123160135155924) (lf 123160135155924)) (node (lf 3359007) (lf 801715503818473480) (lf 3359007) (lf 3359007))) (node (node (lf 14161191059) (lf 9150404794865009737744) (lf 14161191059) (lf 14161191059)) (node (lf 116561454579844) (lf 8265069182209072152622) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 936830092729516052) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 909828284765110284) (lf 3457359) (lf 3457359))) (node (node (lf 1826977) (lf 95661806960664) (lf 1826977) (lf 1826977)) (node (lf 53331750412365) (lf 113254932774976) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248952529) (lf 105015708942384) (lf 17248952529) (lf 17248952529)) (node (lf 3539327) (lf 1044916485195890708) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483101701) (lf 1008906383028650038) (lf 936849882931986480) (lf 2483101701)) (node (lf 1044936279962468488) (lf 524316) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510272597) (lf 1117015860944044108) (lf 6510272597) (lf 6510272597)) (node (lf 9445859000902036996286) (lf 115456506323026) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301739535) (lf 1117015865977405536) (lf 990899677946413124) (lf 5301739535)) (node (lf 31339772715033) (lf 11275305000) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321697) (lf 105012488208392) (lf 6510321697) (lf 6510321697)) (node (lf 3359023) (lf 891787500795248648) (lf 3359023) (lf 3359023))) (node (node (lf 116558232961156) (lf 1080943082922835984) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035941177349128326) (lf 1008906378532094006) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835899561) (lf 12818186276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293529) (lf 111058459639820) (lf 3293529) (lf 3293529))) (node (node (lf 4362346521) (lf 475160) (lf 4362346521) (lf 4362346521)) (node (lf 132505178595473) (lf 1117012562409111616) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434676557187077582389332) (lf 127550328922160) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 10939924496) (lf 120952453464100) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 4764852231) (lf 13086851136) (lf 1044946171204288560) (lf 4764852231)) (node (lf 26941189333009) (lf 117653516156956) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398212635) (lf 8855401042256591503444) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 666607514862911496) (lf 3162371) (lf 3162371))) (node (node (lf 26939175854093) (lf 1116971880478343184) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957909018) (lf 100067235512366) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 101161445556236) (lf 1990885) (lf 1990885)) (node (lf 3309881) (lf 101158828146700) (lf 3309881) (lf 3309881))) (node (node (lf 31337759285257) (lf 8043708236831480463376) (lf 31337759285257) (lf 31337759285257)) (node (lf 1053962173196812426) (lf 1116992771199696950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974507) (lf 122609640030244) (lf 1974507) (lf 1974507)) (node (lf 3309923) (lf 747678909788897300) (lf 3309923) (lf 3309923))) (node (node (lf 1315106069256880132) (lf 15033171992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 118211795902611) (lf 116562057658446) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 1044940129259290680) (lf 16577781975) (lf 16577781975)) (node (lf 13086752792) (lf 891820483057057828) (lf 13086752792) (lf 13086752792)))) (node (node (node (lf 79790579942186610048679940) (lf 14631067738) (lf 882803391284674610) (lf 79790579942186610048679940)) (node (lf 16308953267) (lf 783718698434543656) (lf 16308953267) (lf 16308953267)) (node (lf 53332555817037) (lf 122610311200831) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326221) (lf 909801896485879816) (lf 3326221) (lf 3326221))) (node (node (lf 87970662170760) (lf 783705505100316688) (lf 87970662170760) (lf 87970662170760)) (node (lf 565315) (lf 1008901980485582894) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 122610311200780) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 107756703268876) (lf 3260741) (lf 3260741))) (node (node (lf 10477894764999764770828) (lf 4295196696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 43435743043599) (lf 14630469690) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 909832139229970470) (lf 16040911023) (lf 16040911023)) (node (lf 3342709) (lf 7453313349478921994260) (lf 3342709) (lf 3342709))) (node (node (lf 8486322024707362447522) (lf 1080980466318344216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734814781461) (lf 136353804124246) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1004423676336767044) (lf 2056315) (lf 2056315)) (node (lf 10939269148) (lf 936839987327270950) (lf 10939269148) (lf 10939269148))))) (node (node (node (node (lf 1204359) (lf 927848737299611694) (lf 107759924707370) (lf 1204359)) (node (lf 57727112224777) (lf 92367298560028) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 1117009263874179148) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 1044946171204460618) (lf 2105591) (lf 2105591))) (node (node (lf 15944059559947) (lf 113260637421646) (lf 8560280143281303289912) (lf 15944059559947)) (node (lf 101717107859607) (lf 1008898681950699560) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 909832137216704520) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 936823494652854280) (lf 3522847) (lf 3522847))) (node (node (lf 14161240211) (lf 927820693310488592) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1004423673115541524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244369) (lf 891820483057057804) (lf 3244369) (lf 3244369))) (node (node (lf 1237135) (lf 1008901980485435416) (lf 1237135) (lf 1237135)) (node (lf 53331750412305) (lf 136347495530560) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 122608834625584) (lf 7852679251) (lf 7852679251)) (node (lf 89619861536784) (lf 936839987327189028) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 4630618117) (lf 1335354) (lf 891820483057057840) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 136347495432220) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510272537) (lf 136347764326476) (lf 6510272537) (lf 6510272537)) (node (lf 8658067553) (lf 120954064461916) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301985295) (lf 783705503086870544) (lf 8560226109981379395658) (lf 5301985295)) (node (lf 66524816023593) (lf 1116985074618302504) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976714698912) (lf 81370235961356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211569) (lf 936823497069035528) (lf 3211569) (lf 3211569))) (node (node (lf 3691192343) (lf 113259361976336) (lf 3691192343) (lf 3691192343)) (node (lf 50033081294923) (lf 12214435894) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425576) (lf 101161445556260) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440987) (lf 115456506216460) (lf 3440987) (lf 3440987))) (node (node (lf 6510092321) (lf 8321974296) (lf 6510092321) (lf 6510092321)) (node (lf 131955422773392) (lf 123153624596544) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936101522781798484) (lf 891817741525762098) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 954852740864573456) (lf 882803388063301668) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 79187223900077411688054791) (lf 123156241842240) (lf 1044949469739221040) (lf 79187223900077411688054791)) (node (lf 62125695688721) (lf 136347495530524) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439179) (lf 1008922873085821012) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 7453151213295266594824) (lf 3285391) (lf 3285391))) (node (node (lf 44531361882121) (lf 9663905808) (lf 44531361882121) (lf 44531361882121)) (node (lf 516155) (lf 819750798014988334) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 108864469516300) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 114354578292748) (lf 3506491) (lf 3506491))) (node (node (lf 3825410057) (lf 7896161305839299887120) (lf 3825410057) (lf 3825410057)) (node (lf 51132458688581) (lf 8855446061760190873654) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 127550328922148) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 81371645427732) (lf 3309929) (lf 3309929))) (node (node (lf 56628003266567) (lf 113254932774936) (lf 56628003266567) (lf 56628003266567)) (node (lf 120410953375891) (lf 131955220676686) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131113) (lf 122607895478328) (lf 8121131113) (lf 8121131113)) (node (lf 5100822552) (lf 1044942872669356068) (lf 5100822552) (lf 5100822552)))) (node (node (node (lf 9740061028098951421956) (lf 16107044899) (lf 7305793459875714990136) (lf 9740061028098951421956)) (node (lf 1515699) (lf 8264925063722461151272) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 666607515869544456) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522833) (lf 1044909887320260616) (lf 3522833) (lf 3522833))) (node (node (lf 936836693155233928) (lf 8264925050528321617936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1614019) (lf 11677564974) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 12818743308) (lf 1908965) (lf 1908965)) (node (lf 3211591) (lf 108856349163532) (lf 3211591) (lf 3211591))) (node (node (lf 10478164982626875768844) (lf 131948911755288) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 131405666967755) (lf 1117012562409111610) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454063665) (lf 990896932522786854) (lf 62129454063665) (lf 62129454063665)) (node (lf 3219847) (lf 828743703081713684) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 1117010363385823256) (lf 1384489) (lf 1384489)) (node (lf 6241820693) (lf 136354072559706) (lf 6241820693) (lf 6241820693)) (node (lf 8389615675) (lf 107764958265412) (lf 8389615675) (lf 8389615675)) (node (lf 113260637044764) (lf 7674674288259443916838) (lf 113260637044764) (lf 113260637044764)))))) (node (node (node (node (node (lf 286725) (lf 92369915953192) (lf 882796794214907942) (lf 286725)) (node (lf 31339370061863) (lf 1117024657037197336) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132995510293) (lf 136355548954736) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025499227619420) (lf 1044943978019749958) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 756683911430455428) (lf 113260637044812) (lf 8560172056890246201400) (lf 756683911430455428)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 122604673597448) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 8560036922513145774088) (lf 3424537) (lf 3424537))) (node (node (lf 3422724115) (lf 819734301314039824) (lf 3422724115) (lf 3422724115)) (node (lf 55531042086981) (lf 123156980039726) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 105013292957716) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 7785021452) (lf 3162443) (lf 3162443))) (node (node (lf 778267) (lf 11274616856) (lf 778267) (lf 778267)) (node (lf 131405532717255) (lf 14227767360) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 122606687518758) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3506557) (lf 882786898610257940) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597579) (lf 107214061666350) (lf 945853783786012720) (lf 1597579)) (node (lf 101716168335497) (lf 1080959575597105180) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211661586583) (lf 1117010363385823308) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056431) (lf 990906280049344592) (lf 2056431) (lf 2056431))) (node (node (lf 9887580933094851559428) (lf 1008923977362178134) (lf 909834884653596740) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 113260972589096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 7674674271766769500168) (lf 3309861) (lf 3309861))) (node (node (lf 46731190542357) (lf 79173159174160) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736546106338197510) (lf 1116988373421981742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 81371645861908) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227987) (lf 909835981346619404) (lf 3227987) (lf 3227987))) (node (node (lf 8191210140627507527822) (lf 100059853537304) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 113258019799104) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 114355585286192) (lf 16577880275) (lf 16577880275)) (node (lf 878297594512916496) (lf 97859890708516) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 13221568645) (lf 131952334995514) (lf 1044942872669356080) (lf 13221568645)) (node (lf 25841409253391) (lf 14630469660) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967193) (lf 963883578277150798) (lf 8120967193) (lf 8120967193)) (node (lf 8657969249) (lf 74769206706184) (lf 8657969249) (lf 8657969249))) (node (node (lf 11745222795) (lf 79169937670160) (lf 11745222795) (lf 11745222795)) (node (lf 12416639145) (lf 8265123222106065813544) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 122606686879756) (lf 942181) (lf 942181)) (node (lf 3326259) (lf 828743699054886924) (lf 3326259) (lf 3326259))) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 99740291233317385788735498) (lf 131953610063926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266859) (lf 122608834625572) (lf 8255266859) (lf 8255266859)) (node (lf 3375457) (lf 828743699055018004) (lf 3375457) (lf 3375457))) (node (node (lf 417827) (lf 131948912050200) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 14227767372) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 122607492825138) (lf 7986667575) (lf 7986667575)) (node (lf 1116982327450206224) (lf 882806686598234148) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 11208351879) (lf 13087244352) (lf 127551134302256) (lf 11208351879)) (node (lf 11216124826914795094032) (lf 119855089664028) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407855819) (lf 9150593986731289870426) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 747672307484622856) (lf 3178761) (lf 3178761))) (node (node (lf 82209907356971112272592904) (lf 92368640737296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 70922862534705) (lf 1008901980485533742) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 114362027737100) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 91262686642188) (lf 3473729) (lf 3473729))) (node (node (lf 6107389979) (lf 8265123208911926280208) (lf 6107389979) (lf 6107389979)) (node (lf 51132727140365) (lf 119852807749690) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347)) (node (lf 3482023) (lf 936830091722620948) (lf 3482023) (lf 3482023))) (node (node (lf 96218610196615) (lf 136347495530520) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056095482002) (lf 123159530176596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956185273) (lf 1004413780731969604) (lf 141303956185273) (lf 141303956185273)) (node (lf 119859854393368) (lf 1044946171204288548) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008898686447255592) (lf 107756703318058) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 92363272028188) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510330785941) (lf 963883575726948428) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056879) (lf 122608835002438) (lf 1056879) (lf 1056879))) (node (node (lf 1138699) (lf 123156241842252) (lf 891813889074315320) (lf 1138699)) (node (lf 65424633258023) (lf 819747499480105000) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 105012487651336) (lf 68725718491165) (lf 68725718491165)) (node (lf 3473693) (lf 909801896485928968) (lf 3473693) (lf 3473693))) (node (node (lf 10134659219) (lf 7896026197850478526480) (lf 10134659219) (lf 10134659219)) (node (lf 11953940565910645915652) (lf 1008901980485681198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 909808494965243924) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 97864319909900) (lf 3457357) (lf 3457357))) (node (node (lf 1319063) (lf 92367298560024) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125265038) (lf 16107044928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 127556167467050) (lf 132507192074449) (lf 132507192074449)) (node (lf 3408255) (lf 8117513229723985657876) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 13087719478) (lf 882806686598234160) (lf 1089541)) (node (lf 101166412513416) (lf 100060658843676) (lf 101166412513416) (lf 101166412513416)) (node (lf 1108007568553951382) (lf 1117012562409111628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 114356994695248) (lf 2023615) (lf 2023615))) (node (node (lf 1140973579) (lf 1117012567442522202) (lf 8117513256112264724548) (lf 1140973579)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 1044909887320743944) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411))) (node (node (lf 10182981046451145187332) (lf 954842291477413904) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 118211393151111) (lf 1116992771199549494) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 12818137124) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178841) (lf 945866977925742604) (lf 3178841) (lf 3178841))) (node (node (lf 4362346525) (lf 1116992771199516696) (lf 4362346525) (lf 4362346525)) (node (lf 12396716473473078755344) (lf 1080981565829988416) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16309182643) (lf 120952655151152) (lf 16309182643) (lf 16309182643)) (node (lf 107212047859728) (lf 111055640854564) (lf 107212047859728) (lf 107212047859728)))) (node (node (node (lf 2617319431) (lf 548928) (lf 108859436351536) (lf 2617319431)) (node (lf 130854635823246) (lf 1015836) (lf 130854635823246) (lf 130854635823246)) (node (lf 1794139) (lf 9150666037728258162766) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 990866690986311688) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892968591) (lf 981863889643962384) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475176) (lf 1008898683830009896) (lf 136351858475176) (lf 136351858475176)) (node (lf 106994141370981130044981282) (lf 6375735308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522871) (lf 91262015537164) (lf 3522871) (lf 3522871))) (node (node (lf 14429905047) (lf 1080943082922934288) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173398212802) (lf 963870381587398710) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925323) (lf 114355585286180) (lf 1925323) (lf 1925323)) (node (lf 3514795) (lf 1044916484390027284) (lf 3514795) (lf 3514795))) (node (node (lf 1315106069458231330) (lf 13825064984) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102158438020455122562727954) (lf 16107044940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743)) (node (lf 107214597963800) (lf 990893079265738788) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 828760195756130354) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 136347764326428) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 1117024657305698416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 828737101985251336) (lf 3178765) (lf 3178765))) (node (node (lf 82209907429036952849055752) (lf 783705503892357136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11806492703664705503264) (lf 11677466670) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1876069) (lf 115455096930316) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 909818389160312844) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 1116971880747565072) (lf 15944730714125) (lf 15944730714125)) (node (lf 1695823) (lf 8322023482) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 882810541465698342) (lf 16040943823) (lf 16040943823)) (node (lf 3195253) (lf 81371645476884) (lf 3195253) (lf 3195253))) (node (node (lf 100617059360903) (lf 1008919572671741976) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852433491) (lf 119861129461846) (lf 7852433491) (lf 7852433491)) (node (lf 136905708339384) (lf 945863680263340100) (lf 136905708339384) (lf 136905708339384)) (node (lf 10939760664) (lf 801731996492890150) (lf 10939760664) (lf 10939760664))))) (node (node (node (node (lf 1335429) (lf 95668450983982) (lf 7785021482) (lf 1335429)) (node (lf 57727649128485) (lf 981877083783626780) (lf 57727649128485) (lf 57727649128485)) (node (lf 120960574963860) (lf 963886874261880908) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007711) (lf 990902981514461258) (lf 1007711) (lf 1007711))) (node (node (lf 13624270987) (lf 1008919579315667022) (lf 8560226100085774745656) (lf 13624270987)) (node (lf 93696104730988573316399126) (lf 11274813480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15034196186) (lf 882810539452432392) (lf 15034196186) (lf 15034196186)) (node (lf 3408159) (lf 828737101985349640) (lf 3408159) (lf 3408159))) (node (node (lf 12013723795) (lf 819734305340571664) (lf 12013723795) (lf 12013723795)) (node (lf 125357547602052) (lf 9150512897748741242926) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 945860935041040404) (lf 16577781959) (lf 16577781959)) (node (lf 3490127) (lf 936849882931986444) (lf 3490127) (lf 3490127))) (node (node (lf 1269911) (lf 11677319192) (lf 1269911) (lf 1269911)) (node (lf 62127843434573) (lf 117653516156992) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731804368) (lf 107764957872176) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 89619861889040) (lf 91262686642212) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 4630585349) (lf 1116999922186387510) (lf 990893079265738800) (lf 4630585349)) (node (lf 127555698237576) (lf 5100797980) (lf 127555698237576) (lf 127555698237576)) (node (lf 8120885333) (lf 123153624596556) (lf 8120885333) (lf 8120885333)) (node (lf 2105473) (lf 122609640308818) (lf 2105473) (lf 2105473))) (node (node (lf 5301723147) (lf 131952335093872) (lf 1044942873474957380) (lf 5301723147)) (node (lf 66524279136297) (lf 963862685006004264) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095471648) (lf 74774576095240) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457327) (lf 909801899304763400) (lf 3457327) (lf 3457327))) (node (node (lf 1237015) (lf 1116971880478670864) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 1080963973643763766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 6375735332) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342681) (lf 990906273405468684) (lf 3342681) (lf 3342681))) (node (node (lf 6509830169) (lf 5100748824) (lf 6509830169) (lf 6509830169)) (node (lf 132506252353681) (lf 119855089664064) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936103172250681444) (lf 12818743344) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 13087408144) (lf 127550328537124) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 2617434119) (lf 113260637044800) (lf 111058459639856) (lf 2617434119)) (node (lf 62125695688745) (lf 119852807847964) (lf 62125695688745) (lf 62125695688745)) (node (lf 104575551798932480008470554) (lf 8265123246295321624660) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3187075) (lf 6567707497755597504520) (lf 3187075) (lf 3187075))) (node (node (lf 26939175854089) (lf 79173158895632) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751532957843482) (lf 8264961095818015064110) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 107764957872140) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 107756703219724) (lf 3359035) (lf 3359035))) (node (node (lf 1677893641) (lf 8265069165716397735952) (lf 1677893641) (lf 1677893641)) (node (lf 44535388921925) (lf 100063880249398) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974501) (lf 120952655151140) (lf 1974501) (lf 1974501)) (node (lf 3342691) (lf 81367082024980) (lf 3342691) (lf 3342691))) (node (node (lf 1368103) (lf 16107044888) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 117661569302606) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 1044936275599810616) (lf 16577781943) (lf 16577781943)) (node (lf 1335320) (lf 909834881834975268) (lf 1335320) (lf 1335320)))) (node (node (node (lf 9740061023700435124228) (lf 14631329882) (lf 891810590539431986) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 95668786282536) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 127556167467103) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375377) (lf 936823494652755976) (lf 3375377) (lf 3375377))) (node (node (lf 936836693155233928) (lf 7600842263873569800208) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 581699) (lf 1080959575597252654) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 127556167467020) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 108856349114380) (lf 3293509) (lf 3293509))) (node (node (lf 10478164982626875818004) (lf 229400) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 100949364644900102929465358) (lf 16107044922) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 936853736994242598) (lf 16040714415) (lf 16040714415)) (node (lf 3252619) (lf 7674674278363839266836) (lf 3252619) (lf 3252619))) (node (node (lf 8486285992611741450374) (lf 1117009263874179096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158293) (lf 14362312790) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615731) (lf 1044942878508122180) (lf 8389615731) (lf 8389615731)) (node (lf 1335324) (lf 1044926379994775590) (lf 1335324) (lf 1335324))))) (node (node (node (node (lf 1335431) (lf 1008913530592428078) (lf 909835981346619434) (lf 1335431)) (node (lf 31339370061833) (lf 95661806960668) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839151175) (lf 116556554731596) (lf 5839151175) (lf 5839151175)) (node (lf 2105583) (lf 1044957722653294666) (lf 2105583) (lf 2105583))) (node (node (lf 42333143932939) (lf 963886881576763476) (lf 7674737355146901635140) (lf 42333143932939)) (node (lf 135802102669479) (lf 1080956277062369320) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 909801897895477256) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 990866690986606600) (lf 3178789) (lf 3178789))) (node (node (lf 14161436819) (lf 954842291477364752) (lf 14161436819) (lf 14161436819)) (node (lf 47834057990151) (lf 9150593962542034059310) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 909834881834975244) (lf 3260753) (lf 3260753))) (node (node (lf 1564823) (lf 1080959575597105176) (lf 1564823) (lf 1564823)) (node (lf 62127843434513) (lf 8322121792) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 111063492804656) (lf 7852679219) (lf 7852679219)) (node (lf 107212047581200) (lf 1044926379994693668) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 2483200005) (lf 10939367482) (lf 909834881834975280) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 622620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120885273) (lf 7896161339924160348238) (lf 8120885273) (lf 8120885273)) (node (lf 8658067521) (lf 122610311397468) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956875) (lf 819734300642705424) (lf 936859780952752202) (lf 9731956875)) (node (lf 66524816023577) (lf 92367298854952) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 122605478772748) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244337) (lf 990866692597579784) (lf 3244337) (lf 3244337))) (node (node (lf 5838675991) (lf 116557896908816) (lf 5838675991) (lf 5838675991)) (node (lf 58829979639883) (lf 113261912113206) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465768) (lf 107764957872164) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473755) (lf 1044956066809085964) (lf 3473755) (lf 3473755))) (node (node (lf 15100813457) (lf 524312) (lf 15100813457) (lf 15100813457)) (node (lf 1080987069898670224) (lf 1117024657037197376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250566740) (lf 1004411580500721714) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 954870333050617872) (lf 891810587452260388) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 9597689991) (lf 131952334995520) (lf 114356994572336) (lf 9597689991)) (node (lf 35737416572945) (lf 8322121756) (lf 35737416572945) (lf 35737416572945)) (node (lf 138003542139091) (lf 9150566962934502342742) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 7674512142180183867400) (lf 3293443) (lf 3293443))) (node (node (lf 26940249612301) (lf 1008885487810871312) (lf 26940249612301) (lf 26940249612301)) (node (lf 516151) (lf 95661807058990) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 122608834625548) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 115454224138252) (lf 3350935) (lf 3350935))) (node (node (lf 84626873552489231146975240) (lf 8265105194513416765456) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 42336231399437) (lf 9150593966940080570422) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 12818743332) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 828743699055116308) (lf 3342697) (lf 3342697))) (node (node (lf 88859811120685952419553314) (lf 116553870311448) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605092909203) (lf 136353267253326) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 891820491177246788) (lf 66528306077753) (lf 66528306077753)) (node (lf 113262784528408) (lf 107759924707364) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 7453367412465659838520) (lf 92918464454791)) (node (lf 12416606357) (lf 8855220874082240544808) (lf 12416606357) (lf 12416606357)) (node (lf 53332555767885) (lf 860268901815189512) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178773) (lf 74774575611912) (lf 3178773) (lf 3178773))) (node (node (lf 114359947894920) (lf 8855220860888101011472) (lf 114359947894920) (lf 114359947894920)) (node (lf 1630403) (lf 113261375242286) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 7785406476) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 111055640854540) (lf 3227975) (lf 3227975))) (node (node (lf 270363) (lf 8321728536) (lf 270363) (lf 270363)) (node (lf 114912858300559) (lf 1117024657037197370) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323209296) (lf 1004423674323501094) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3375485) (lf 7674728321559367811092) (lf 3375485) (lf 3375485))) (node (node (lf 26940786663461) (lf 1008926169741606936) (lf 26940786663461) (lf 26940786663461)) (node (lf 7852433477) (lf 14630748250) (lf 7852433477) (lf 7852433477)) (node (lf 8255135803) (lf 107759924928580) (lf 8255135803) (lf 8255135803)) (node (lf 117660831105052) (lf 8560118003799113007142) (lf 117660831105052) (lf 117660831105052)))))) (node (node (node (node (node (lf 155655) (lf 92369916002344) (lf 7453376409769309945894) (lf 155655)) (node (lf 26940786663433) (lf 131949717749784) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327672045589) (lf 16107143280) (lf 64327672045589) (lf 64327672045589)) (node (lf 1711438235534573660) (lf 1044943972181205062) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 92368171745412) (lf 116559171977292) (lf 882806689819557944) (lf 92368171745412)) (node (lf 31339772796967) (lf 819747496258879528) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556749) (lf 860278797419986952) (lf 68725718556749) (lf 68725718556749)) (node (lf 3375389) (lf 747672312719130632) (lf 3375389) (lf 3375389))) (node (node (lf 5570207763) (lf 100065222246416) (lf 5570207763) (lf 5570207763)) (node (lf 11953940565911115702338) (lf 131953073193006) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 81370236190740) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 828760191729549324) (lf 3195211) (lf 3195211))) (node (node (lf 516111) (lf 92364077334552) (lf 516111) (lf 516111)) (node (lf 113813078204559) (lf 14362001472) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 107764957872170) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539325) (lf 891794097865015316) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335443) (lf 100066497347638) (lf 990889780730806320) (lf 1335443)) (node (lf 128105521160359) (lf 1116988373152940060) (lf 128105521160359) (lf 128105521160359)) (node (lf 135804116066455) (lf 117656066375756) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056383) (lf 990906273606893648) (lf 2056383) (lf 2056383))) (node (node (lf 9887797105876965343236) (lf 117658683932758) (lf 8117504248913009967172) (lf 9887797105876965343236)) (node (lf 9076653869361651826838) (lf 116559507521576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 8117396129536604045320) (lf 3326245) (lf 3326245))) (node (node (lf 10182981046451145187346) (lf 9664200720) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736550504384708614) (lf 100059853570102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 122605479559188) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277139) (lf 936857579513495564) (lf 3277139) (lf 3277139))) (node (node (lf 1318945) (lf 12214255640) (lf 1318945) (lf 1318945)) (node (lf 12396716473473078771788) (lf 1080980466318344256) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577880243) (lf 115461539381296) (lf 16577880243) (lf 16577880243)) (node (lf 819744752043212816) (lf 101158828245028) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 13221666949) (lf 136350381572154) (lf 107759924707376) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 15033171996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1549304248956272724) (lf 9150566958536455831630) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8657969217) (lf 74770012012552) (lf 8657969217) (lf 8657969217))) (node (node (lf 13892706443) (lf 927820693310210064) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 981877086065737768) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 12818137100) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 882786895388639244) (lf 3359031) (lf 3359031))) (node (node (lf 14429642899) (lf 136349106503696) (lf 14429642899) (lf 14429642899)) (node (lf 129207314800843) (lf 136351656640566) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891)) (node (lf 3408225) (lf 882786895388770324) (lf 3408225) (lf 3408225))) (node (node (lf 1368227) (lf 136347495432216) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 14362001484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 882810542673657912) (lf 16712130803) (lf 16712130803)) (node (lf 1116999919636250640) (lf 891813885987192868) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 13355835527) (lf 1335372) (lf 7231952437086679138354) (lf 13355835527)) (node (lf 11216124835161333628944) (lf 1080987063388209180) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 120410684874907) (lf 9150666047623862812768) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 74769609555976) (lf 3211529) (lf 3211529))) (node (node (lf 82209907429028706310520840) (lf 756683907336044560) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11806208975238511067168) (lf 1080959575597203502) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990851) (lf 114355585286156) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 828753594659684364) (lf 3506497) (lf 3506497))) (node (node (lf 14698111123) (lf 9150593946049359642640) (lf 14698111123) (lf 14698111123)) (node (lf 51132458639373) (lf 123151745286202) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 1004400584578973734) (lf 16175194343) (lf 16175194343)) (node (lf 3506545) (lf 945837291111579668) (lf 3506545) (lf 3506545))) (node (node (lf 127005338443943) (lf 8322121752) (lf 127005338443943) (lf 127005338443943)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 140754200477928) (lf 936856487451033668) (lf 140754200477928) (lf 140754200477928)) (node (lf 123156241842200) (lf 111058459639844) (lf 123156241842200) (lf 123156241842200))))) (node (node (node (node (lf 1106053) (lf 92369916493864) (lf 108856349163562) (lf 1106053)) (node (lf 57727112241161) (lf 11274616860) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112149942421) (lf 981897974504865868) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056863) (lf 936859785985917002) (lf 1056863) (lf 1056863))) (node (node (lf 2885787659) (lf 131952334995532) (lf 7674755362948341383224) (lf 2885787659)) (node (lf 65424633159703) (lf 92363272175656) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890978005) (lf 74773166424072) (lf 123709890978005) (lf 123709890978005)) (node (lf 3490077) (lf 936823494652805128) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 8264961079325340647440) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115943859833552900) (lf 1080959575597350958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1004413777510744084) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 882806686598234124) (lf 3359055) (lf 3359055))) (node (node (lf 1319055) (lf 819750793317302296) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 16643981376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 7785406506) (lf 17248952553) (lf 17248952553)) (node (lf 3473791) (lf 945837293393559572) (lf 3473791) (lf 3473791)))) (node (node (node (lf 872488965) (lf 100066497495094) (lf 891813885987192880) (lf 872488965)) (node (lf 127555698237606) (lf 1080963973643681820) (lf 127555698237606) (lf 127555698237606)) (node (lf 1108007568553853078) (lf 119855089664076) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958111) (lf 1004423677276291154) (lf 1958111) (lf 1958111))) (node (node (lf 1140973575) (lf 1080987066810892384) (lf 945863681672626244) (lf 1140973575)) (node (lf 35737953558553) (lf 131952670539816) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321745) (lf 1044957718224109576) (lf 6510321745) (lf 6510321745)) (node (lf 3195179) (lf 8560172030501967134728) (lf 3195179) (lf 3195179))) (node (node (lf 14295408787) (lf 963849490866372624) (lf 14295408787) (lf 14295408787)) (node (lf 1035945575865442498) (lf 12214337590) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 6375686180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211609) (lf 990902974870536204) (lf 3211609) (lf 3211609))) (node (node (lf 6509830173) (lf 100063880069144) (lf 6509830173) (lf 6509830173)) (node (lf 132506252353743) (lf 1117010363385823296) (lf 132506252353743) (lf 132506252353743)) (node (lf 1126035163082014898) (lf 122610311200816) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 89619861864464) (lf 114354578391076) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 4764803079) (lf 1597504) (lf 936859778536783920) (lf 4764803079)) (node (lf 1071961176664227982) (lf 113254932774940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 1080977168588996686) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952545) (lf 666607514057605128) (lf 17248952545) (lf 17248952545))) (node (node (lf 1187857) (lf 1008885487810838544) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 819750793585803310) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 105015306240012) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 3221520396) (lf 3211577) (lf 3211577))) (node (node (lf 963870385950048390) (lf 1116971880478769168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 981897982089117834) (lf 981884780365316150) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 115461539381284) (lf 16040943819) (lf 16040943819)) (node (lf 3539297) (lf 81371645378580) (lf 3539297) (lf 3539297))) (node (node (lf 10773348921001831055364) (lf 14227767320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410953392339) (lf 16643981388) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 936853738202202168) (lf 16577880279) (lf 16577880279)) (node (lf 10939219992) (lf 1044936275599491108) (lf 10939219992) (lf 10939219992)))) (node (node (node (lf 1122313) (lf 14362632278) (lf 7305793456577180106802) (lf 1122313)) (node (lf 11289920815357025861650) (lf 6715398561528040243240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 122608700391487) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 882780298319003656) (lf 3244301) (lf 3244301))) (node (node (lf 114908697059465) (lf 783705504295010320) (lf 114908697059465) (lf 114908697059465)) (node (lf 96718788228421268019740704) (lf 95662612414510) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 120959097602060) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 936839987327189004) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 95660598853656) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535523139655) (lf 622650) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791)) (node (lf 3277173) (lf 7231952420594004721684) (lf 3277173) (lf 3277173))) (node (node (lf 127005875364007) (lf 1080977167783411736) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933397) (lf 123159664394326) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315186360) (lf 1004418178778546244) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 92369915805724) (lf 828753594659766310) (lf 92369915805724) (lf 92369915805724))))) (node (node (node (node (lf 1597573) (lf 107214061273134) (lf 882806686598234154) (lf 1597573)) (node (lf 31338833158153) (lf 1008898681950502940) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112082825364) (lf 981901273039798348) (lf 117112082825364) (lf 117112082825364)) (node (lf 115457138689183988937637950) (lf 1004423676739420234) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624369291) (lf 1080977171206242382) (lf 936849885348102200) (lf 13624369291)) (node (lf 101717107957927) (lf 92364077531176) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832845012) (lf 891817738707189768) (lf 14832845012) (lf 14832845012)) (node (lf 3440927) (lf 882780298319101960) (lf 3440927) (lf 3440927))) (node (node (lf 14161207443) (lf 79169132642320) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276495052932) (lf 927837189072076846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3539279) (lf 990893079265738764) (lf 3539279) (lf 3539279))) (node (node (lf 1269903) (lf 95662612267032) (lf 1269903) (lf 1269903)) (node (lf 44535523155985) (lf 123151745384512) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 107758515421232) (lf 1990771) (lf 1990771)) (node (lf 10939293754) (lf 828753594659684388) (lf 10939293754) (lf 10939293754)))) (node (node (node (lf 1409392645) (lf 100066497888310) (lf 1044936275599491120) (lf 1409392645)) (node (lf 32438747488267) (lf 123151745286172) (lf 32438747488267) (lf 32438747488267)) (node (lf 5839167513) (lf 1117024657037197388) (lf 5839167513) (lf 5839167513)) (node (lf 8658067577) (lf 1044956066809110620) (lf 8658067577) (lf 8658067577))) (node (node (lf 3154239495) (lf 136350381604984) (lf 7674755370644922777670) (lf 3154239495)) (node (lf 66524279136281) (lf 1008898681950797864) (lf 66524279136281) (lf 66524279136281)) (node (lf 141302345474257) (lf 122604674252808) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522863) (lf 8117504215927661133832) (lf 3522863) (lf 3522863))) (node (node (lf 1677910035) (lf 79173159223312) (lf 1677910035) (lf 1677910035)) (node (lf 8486466157489704943750) (lf 1116992771199598646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 105015306240036) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 1044949469739221004) (lf 3359067) (lf 3359067))) (node (node (lf 4362346513) (lf 131948912001048) (lf 4362346513) (lf 4362346513)) (node (lf 131956429430990) (lf 1080987063388209216) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250681428) (lf 7785406512) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 89619861962768) (lf 7785021476) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 4764917767) (lf 116559171977280) (lf 945870276460675120) (lf 4764917767)) (node (lf 35737416622097) (lf 123151745384476) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357961242) (lf 9150566961834990714964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 6789068426640514777096) (lf 3219847) (lf 3219847))) (node (node (lf 44533509398543) (lf 819734300642738192) (lf 44533509398543) (lf 44533509398543)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 107758515421196) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 108856349065228) (lf 3391803) (lf 3391803))) (node (node (lf 3825410069) (lf 9150512881256066826256) (lf 3825410069) (lf 3825410069)) (node (lf 51132727140427) (lf 8265069186607118663734) (lf 51132727140427) (lf 51132727140427)) (node (lf 16108044516) (lf 122610311200804) (lf 16108044516) (lf 16108044516)) (node (lf 3178857) (lf 891794094777778196) (lf 3178857) (lf 3178857))) (node (node (lf 30239724216359) (lf 16643981336) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 119860592590926) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 105015709433912) (lf 16577650871) (lf 16577650871)) (node (lf 1597464) (lf 936856480001851428) (lf 1597464) (lf 1597464)))) (node (node (node (lf 9740061028098481635332) (lf 15033720928) (lf 909824989048946738) (lf 9740061028098481635332)) (node (lf 133602945163411) (lf 783718699239850024) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 105012487356424) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457297) (lf 945830694041714696) (lf 3457297) (lf 3457297))) (node (node (lf 114358941237384) (lf 7822203192758487072784) (lf 114358941237384) (lf 114358941237384)) (node (lf 614467) (lf 1116988373153087534) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 127550328922124) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 101158828245004) (lf 3342661) (lf 3342661))) (node (node (lf 10478164982626875817996) (lf 5100503064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 100949364644900102929432590) (lf 16643981370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 945860936248999974) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3449251) (lf 8117396136133673811988) (lf 3449251) (lf 3449251))) (node (node (lf 8486322021408760414342) (lf 981902372551442456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241820741) (lf 123159932829786) (lf 6241820741) (lf 6241820741)) (node (lf 8389615723) (lf 1044942872669577284) (lf 8389615723) (lf 8389615723)) (node (lf 1597468) (lf 91267250126886) (lf 1597468) (lf 1597468))))) (node (node (node (node (lf 1597575) (lf 1116988376039227438) (lf 882803388063301680) (lf 1597575)) (node (lf 57728186064937) (lf 11677319196) (lf 57728186064937) (lf 57728186064937)) (node (lf 7986667591) (lf 981902372551442508) (lf 7986667591) (lf 7986667591)) (node (lf 2105567) (lf 111058459811914) (lf 2105567) (lf 2105567))) (node (node (lf 15944059559941) (lf 1008922877850550356) (lf 7674755369545411149892) (lf 15944059559941)) (node (lf 135801968418983) (lf 1116985074618204200) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 936853734980976648) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 1044909887320358920) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 963849490866323472) (lf 1220629) (lf 1220629)) (node (lf 56630687883271) (lf 1008901982364893230) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 1044916484390510612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342673) (lf 936856480001851404) (lf 3342673) (lf 3342673))) (node (node (lf 1826967) (lf 1116988373152940056) (lf 1826967) (lf 1826967)) (node (lf 62128917192781) (lf 981897974504865856) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896947) (lf 111057050353712) (lf 7986896947) (lf 7986896947)) (node (lf 89619861569552) (lf 3221569572) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 4630683653) (lf 113260637044794) (lf 936856480001851440) (lf 4630683653)) (node (lf 1433647) (lf 13825064988) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 9150539936938691559502) (lf 8120967253) (lf 8120967253)) (node (lf 8658034801) (lf 127556167565416) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731956871) (lf 79168729710608) (lf 945866980207509578) (lf 9731956871)) (node (lf 66524279021593) (lf 8265069178910537269288) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564843680) (lf 12818087948) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162419) (lf 1044909888126124040) (lf 3162419) (lf 3162419))) (node (node (lf 3691175943) (lf 117657408552976) (lf 3691175943) (lf 3691175943)) (node (lf 99739700883462732043010058) (lf 116560447045686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621449384) (lf 107758515421220) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490139) (lf 120954064437260) (lf 3490139) (lf 3490139))) (node (node (lf 303139) (lf 5100797976) (lf 303139) (lf 303139)) (node (lf 1080987069898670224) (lf 131949717749824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543)) (node (lf 1008895936393117712) (lf 909824986230177828) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 10134560903) (lf 136350381572160) (lf 115456506216496) (lf 10134560903)) (node (lf 62126769446953) (lf 981897974504865820) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439131) (lf 9150593984532266614870) (lf 121510733439131) (lf 121510733439131)) (node (lf 3318163) (lf 8117233999950018412552) (lf 3318163) (lf 3318163))) (node (node (lf 44533509398541) (lf 1116971880478375952) (lf 44533509398541) (lf 44533509398541)) (node (lf 516143) (lf 11677417518) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 111063492804620) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 120952453365772) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 8855401004873196158992) (lf 1269787) (lf 1269787)) (node (lf 51132458688525) (lf 1080963974449463350) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960495) (lf 7785406500) (lf 7449960495) (lf 7449960495)) (node (lf 3285391) (lf 882786895388868628) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 117653516156952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 13825441870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131065) (lf 1004411581708681284) (lf 8121131065) (lf 8121131065)) (node (lf 116561319460888) (lf 909835981346619428) (lf 116561319460888) (lf 116561319460888)))) (node (node (node (lf 92918464454789) (lf 16107044931) (lf 7674728341350577111096) (lf 92918464454789)) (node (lf 1466517) (lf 783718702461075496) (lf 1466517) (lf 1466517)) (node (lf 53332555767837) (lf 666607518017028104) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277077) (lf 747672308155727880) (lf 3277077) (lf 3277077))) (node (node (lf 1204243) (lf 9150368766067990708240) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 105013292859412) (lf 1876165) (lf 1876165)) (node (lf 3260743) (lf 114354578391052) (lf 3260743) (lf 3260743))) (node (node (lf 270351) (lf 819747494782369816) (lf 270351) (lf 270351)) (node (lf 131405666967751) (lf 136347764326458) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323209264) (lf 1044940128051331110) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3391869) (lf 7748515297854340235284) (lf 3391869) (lf 3391869))) (node (node (lf 31338833174565) (lf 1117012562409111576) (lf 31338833174565) (lf 31338833174565)) (node (lf 5704818709) (lf 131956428636256) (lf 5704818709) (lf 5704818709)) (node (lf 16846315739) (lf 122608700784708) (lf 16846315739) (lf 16846315739)) (node (lf 131952334995484) (lf 7453367402570055188518) (lf 131952334995484) (lf 131952334995484)))))))
set_option maxRecDepth 524288 in
private def p25929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfa39cc7810e711b5e3c086d68d371e2c34d46618f16198239bc78b0e6d1c3e3c5870e8dab1e2c36a46c78f161b1a3afc75f0edd1cc63af87308da31d7c368471b8eea1c6a384c7750e111af63ba86bc8cdf1dd4337472f8ef61cba38cc77b0e311b3e3bd86ce8d771dec35d44cd8ef21332329c7790ca51c863bc87208c2f1e3c30b47558f26185a3a9c78d0c2d1d463c886168d371e2430b44cd8ea2133234cc75509991a5e3a984cc83131a640c446938d360622331c69703111986349818880b7198c02d400d8cc2003232ec65d0019196632c800c8ca7194c0065181808e104418c42d385b60b4a16ac2db05a9115e24f845686ef128c1bb433f85ee0cfa1a1c2f706850f3617c83cc9d830ffc760431785f60c5a8b2c1c722c9459e1809166a28f151c8a351358b5a44d2884c2f32211443e031910ea23b0bd488e431585f60c521eac4a707a9022e171808a84970b8c125438f89560e3a189c2fb06250c6617d831886230bec188434f85fe0d3a1a6c2ff06990e262558388871b12ac1c642a385c20a8a153c2e1054d0aa617082a883ef071c0fb41f3838e07ca0fcc1c703f10f9618083e487bf0c041ef41f1838e07c219ac2fd066910c62548430885f12a4217442d895210b2150c2e105410a9617082a4a1ab031486a4279839209e219bc2fd066d0cce17e8332865f0bf4197433185fa0cc21a8c2ff06a10d4e17f835287c70c041f14429895210a2215c4a9085512f625284bc88df129c237446b894e11aa234c4a708d111b6253846c8977129425d44b9894a12e28bac2fd22e944062549100a21b0b84886517f8ad616528bec76b0b711a163bb8684849b07c40fb851304991a5634a81888d931ddc36450ffa1fe09b28bcd1790b7145ee2dc830d22f31bd43b851778d021dc28bac06d0a320cda8b9c0c9018a00aa186c2f30619457e1f6840107fa3dfa542d17322be26141578a84a2bf0ae48af5173937a2cbc1598a94a2e30b8c060808aa2df06b40b08174a2db13ec29d474f835e1d3c8b5c1750d231bac3484317808a0c5a541c50f0a7527e6221843f086a27e24bfc5670aca13aa15ac2b51506260c158897e95070af415b8a82856b0afc15a82bb13492a2e7c283ef215d26b654589aca0bf0c0417d841687e7411c7b683f320bd45a64eb8071128d2a2e8b482b9055e2a2a8b4ca9f05662cda4d6c9ad13160ab44e3516782260f8a8b2c06103ed458e28b85130c6509b60e2826ca2c3096c57b43e186020f828afc9a7055a26f28aec503009e149403b875b0cd31d0c33450f3838e143c0f946b3a1e61aca8adc0b1048d093e171824ea2b313c42925157849615be2b9856f09d508ee0e1808f0475455621e843b1801454e278830ca1430d941b183592141454621e914f96122e3c12b8946a29b453474a80db1ded453606f80e11c91452e7ae81551d29452631186190bdd451e0e1809304751bd63a186f4a28b041c01e83f5220619fc09446818e861a02341c6dd0d05450e26c84db0c05436e28c90da871712941d880c30715450606080f8a27f18f4175513d8d5a1a7289dc2fd095612a419b45e58bc61794319513982aa100409446bf812608e207ec7790d7d03de07e818f01ed44de12a825f11dd03d606180f4a26b04741f2429185ba0a42899c6670ddd44c601a830a84ef00ac8708277054944be3c586b2a25b06440d080f4a2571d1c344c7810d1144a67d78ff304023a6a0fac1c703e9436e0e390daa24f15441a8834d004617fc2755125830603a2891c16308b143ee25580cd21f50f562ff83d508d5447e24e81bb223e12d4890c6e70e971d343a5511f83760bba18ac0470629074627981d0a23b141c02c8326a237080488cc1cf222f01d488ac69f0ccf1dec33345f18786104a2f6c5f10c3617b2889c21b039d444610a81cea21f1354267833283a706fc0e9510d8bae053415247058e0a1de4376510b8af20eea012c02500220c52884c4f5007e102418751078b1e1624319510587ea041c095510389ee074a880c5d7029a10b23b6c12b0cff1a8c32fc75f0cfd195e0c487390f021a52045c56b049d0226045800f011112fe25284be821f13bc33386690cae197c3b6875b0b721324292410d821e04340d250ff8d7e1de43b550fd85f613fc18a50fb8aea0e2a87cc2e3049943de2558575071d43d6255838a8e031d0c38050f38f161d8237cc7790e09195632a86f8800b0014000850503bd1c9e37c87790ead1c361b5868d0e0f1d9438646ad8ef21ab237dc6fb0e0d196e32d8726a1e3140c19250ef8a4a1d6632b87588d83196c36046fb8cae1bea876c5db0a491aae3bd86aaa1d70bec27e831484930b8c12450e985f60c52873c6ab0ef61aba7a3cf4705023f12354c7790d5143963a486778eca19da871c147029600aa870c149028a00aa86fc0b104ae03aa86ec4fb0b29436e03681f6a1b31b543c5877c85db0b6417650d780fa01fc01550d58c42187412650d3888210fc21989faa123434c841835d2121434e1af836720f943464f28c33087630920e7c1bf039d433686690c9219f2f2c1d28938a19b2f34865cbff07422512864c39f072a2f62863c06500d206927c6c25904c623fa760c3eb07ee3e32184c2f307fe0c22721d0c71c8600bc0198ec09c87431c72780391c85431e0188037007a3912862c1bb05d5) (q (ReplayFast.packedGroup 6 0x360414085df1ad143ae694802d008243ac6b6529189ee360235bc6b70ea945de8bb8128a51f330c0d08191190e03cc06c821d11c519be33786a0a51b00f4094867f039d4a2e310862d0bdd4a262819158a50f143419a52858b46042c1e552838c4218b42f5528183a616e493fc75f0d4549f602290e8a4f716742dc52798426358a93bc4fd062d49d617082e324e701840f852118aba4842360c3af0d81446e1d9911aa4e30b6c2fd869aa4df010418391c5039d16ae0e3824a8b4f16ac2d3526d8bf6181a935d17321f149a601e81ca82ef02840d58176a4cf12f4932c61b085d498e0de83b50d81498625f925f831e43d292ec19508dd478e05d91e2a4b701dc92cd115039d495e32685eaa4ab02f405f802aa4a74674177525182c2493e2fd82d2a49b1754154524b877612fa924c48502ed1b6636486d8a48f12348fd5245842e3ed2921c4f90619490692092431f9e084c81b52438442086c7d352419d2a3aa410a8e6ca47f43840158271054948f62688536a4770adc09d85c3052548e64e99155a2aa2fba912d22513ad48de16d85fb0ab61a6a91ac14d086148ce9188bf3088a2742918c4390876275a08dc44521a1045e08d8117034948be1eb849494cb1204241847314c948b60228086a4570f3c214497d92fa1204242897692fb279c241897ca4530f3c20b522788822fa2912c43f139d298e240848308fa298a911c13b027a2d32910c0110032021a5bcc5fb0bf22de290fc947180a0e745ee521d8aea03341c642d585aa486e36b86e0a3e747cc18551998376466290cc393074224ea29fc1ab0c72028488f453d8a7a133c29f5125835619e43479124a42f03240f6824e8d170f3c21640d582c20b6c0d580d502e6034c06c86630d0a057206ac68b0d0e1a1433080d502b948062ba9200a42b09240cd82a8a42717e4303521184b6160a907d1fd02e929a69078a69091a30ca907c4850902296a906c0430105482e3898748a41304f40c45207829a10ba366c2910d9a1d52902c0b301622c528d4c63b2351480e2ac91c8a403033412747178d261c5a8ffc6190c3a11b40cb90f496f717ec2fc8b7aa3fb1a3c36d51fb82c217ec8d78176a3f30b6c36a866105a604d413482a4a3ef078c12582490c52066c1535183819a460a8fac6730ded47ce29287590ddd47c60228312a32706ec8c951ef85da05dc8f6c68f0dcd47ae8e2830c8d83193c25f4137827204dc13686c10cb11c4639c8710a36f18f48db51e99e023be41ad8efca3cf173c31951e58676478e2b183748b4f169c31951e18a4a477e3ac869ea3bb00ec0545051a0a20d9c1af903ca0a3410c1ae9050a3b71a740e9511f8162157488f51d982c205da8ebc63d05d947560d5874723a7121431d84b4a3a305842fd82d4a39f18f48e6c2ed2397181c3b786e0a39302ac87c51c7830646da8e2c6a70ded17f6897867488b317f419d8458a38701fc07b51c1a1c20a9a8dfc0bb06ed46f62aa84eaa37711bc23683cf09311d1e2fd84850c761d1a8dcc257016246de176919d01d146d62ae8259234246ce8c68582a36318e424681630bf20cec30386dd08b11a263448694a35f181c348c6910f0d46b610080e2a35701840fa51a98e8e12d2892d12502ed469e28781f4a34b13fc18851578ad2030c2ca90dd22ae0e328d1c51906691b7636e87848c1b04940ba45878c5210ba2c0c5870c1a16028d0c1ad233f191c176519d8cf21b9a8cdc0c121f1466632482eca32f05c47b55195818246128c9c64905da448689084b4a3231d8c2c2518fa0860d8c780512b82ee44ac25a518d8dd21da28c5c6530dd946260de84bca30f06f425f4767896a1d2c3b351858ad643e28c1c57521f1456e2b18246a2af143429d43f3a2be0fca8a9ce9707fa3a828a2c4fd062119ee075867b0b0944fe33b868ca273196c37951378e4245f222bc5f908ad44c61ae8fd68e8f181c3b78746a24f083c7da512383121d4288fc0e90b0619ee33d8768a23715a41c6511189ea45ea881c5f90ef143c67d484f51f6d437e0628248a18b15ac125427785c209da126c1c704992a2e1719156935b00cc88d4793a2be2a2a3c8c03122711e3e16c911e8f1b00d48a9478b85be456a15ac2b513591e2613091368f030b6489f477f837e45123bdc2f322611afe2a386be8ef3127c891477785ea43c23bac03d22051d9627b81d283a306fc0e8474d85fe449a3a1c4f32221072e0df81ca85df0b64177423d838608f211cc1c304710d1617b83448e7f06dc86f44b5893a12d2190c2f506410c9e17a832685270b7414941e1838207820eec1c103b9077e0e081de848f0b7c123434185ee0d0214ac2dd052907360df81cc84df071413746eb85b24312175c2d905d50ba616c82e885cf0b64173430b85e60c2a184c03f06110c1e1798306861f0bcc18743cb85f20f2a191c2f506450c9617a832486530bd419443c785f20f1a1e4c2f90791115624f845488b3127c22c437589460dd2349c6eb0d251ba637586e88d9b1bac36646b78dd61ada33dc6eb0cf506263a681888d1f1d3434747158e9a1c5236ec74d0e7d19e63a68678801b1b7400646a78dba1a9a339c6dd0ce519ae36e866a8d8b1b74362465d8e861972399c7430e6519c63a186708e531d0c39447638eca1d8a389c7650e251ad63b286b480b71ddc02d476f8f02) (ReplayFast.packedGroup 6 0x1d760fd821b24ea3252193ca9f02b207c490883270eba1a9c0e6521185c207ec10c821b24ea0b346494327864e353a704c4e10aad353e0ac8dfa864f2a7c6bb8e090a06148c54f815903e2140c02081cf0d4a1bd418686690d3a1954193857905c20b8c65980611a6f07e466fc4cf09b2155a193c04f258610dc19346b384b64844359878a83e334f40f88d5919be34f46ac8d5d07fa176c5f44cdf9aee35041f38cdf03f634dc64192bf1a72353c3ad86f5061a00ec65f4d4fa51217746ae4d378a06013c1f382f30f1a1bb432a83270dde1d6437b866b006a4a9c9444cdf85c20ad41668d3883e335dc6a08d5905c20b8c2ec928b257e0b2c64181f103e6360401a800f0032006c26c84db1a6e337c1f3830d1aba34b6379859d0ebe16e266fcd2d038a013c28182f3258e1bb432a8325064e0db420d835107c2351c6a7854719bd4b1e179878d1aba10240998cfea58b010495d81cea587013c03b52c181b201d295fc22524e94af68ef8520a5771a7c3ac9288a57347ac0e74d8185c20b8c0f881f30036360295bc08f014d326e88581d28eef35dc17082e303e207cc93a804b0032136464b8c9b06a20db43bb52b59aee0b8417185010a0607e40308c96a5671a9437a830aa5630c9c953c43d00ed056627f8158a217477c2914cc78a063086292875d0d4e4a720acca9f05c20b8c0ac8cc7062a43a4007804503e232ac63e910b18ed046e9568c210236277a663ca9f05c20b8c9534929888a30820acccc7153e24a40ac52af84c6096c57752a993ca34569548b529a23004c18c49299aee0b84171831521d20c440078013005a0f9c0f881f903f6136c28782791252344470249298322188420e89cb087605545e58d15081612f2479c92911e609644a652ad8836434421c843d13c14aae26c8350a5530abc15b8b9a82b32a7c17082e302b24a9e28781f9001e43a26c0c4db04f10566663862d153e35dc0ce842f13be05640ad862d153e35dc0ce842f1b02277c66d92a705963092953c2e10c5a2a7c6bb819d085e2d345ca8643254b48ec36386df05d53606310862d0bde35946124cc7953e36041888cc721d137062778dc0a5470c9c26483caa5430c9c1e5929f8cb61bfa8f0c4f323c2074294ec03303a14a6e21d8c6492bb10f4222895ca4332584469843b12cd336e31082e10c5a336a8aec4ef0bb64572885cd77192e140c01b81fb190613cc0e7869f0eb214942ed8cb29b87128c05d81889b7722f415888c099b7179c1664cc787ce35dc17082e3001e0044009802d008e01140f881f903f6136426d85010a1e09e46638cdb1c0a325c688cd0b1a8236ec2798105039e1a9434081550251336e66d8d1d1a2231f467f84f3009e073c34e86a50d3e19543348759064a01d4291836d019e442a66dc2e104f2336c6418cab192213cc0e586a30ebe32cc6e0c59d2521336e17a82e104f2013c1f386210c5a179c6e08cdb1ab244b46ae4dc18c4218b42f38dc11b8644b60aa85db13ad336e0df810519b607440e784f71c7d336e34e86a50ca61a0404e812a998f33d466d8c77197e331c027835103a20db434e86550eed337e2d184cc998f33d465c8cdb199e337c63b8cbf198e0bd40e28105009e024c0e88dd78cba1a926c0c391034218c46bb838d0c4206448748045225a12fc6bfd21917b20e5c4a14d7b84f20a0a6bbc2e105c635b628c806d03f135966b285e10bbe38fa6b2cdd30bb6375a681c01903f1330e27e8314953f2a7c6818cc31ada34a627f8314998735946bd8d2906ce330a694cd651af634a42018d809a5334a46b4c04109f20c3c37b86a703a535966948a9f1a0635a46bf8d771ada010427c8d64a533056c03b4d7789fa46026b4cd691aee2a7c6818d29253235b4189c04708220c4a94cc4f300820fac93cd1eb03a535960e986a50dea3592875c503064135a654f8d03081a34a42798d631ada01040e986a50dea34a402084f31acb0c341fe8d809ac7011c1894a9f9ac62a7a643c06306692a7e94d8c870d3a03f4351875f1a5200f43528681025604a493c8d81153e06b487585bb0b7218f415e82eb1ad21b8c13d86c91aca48ec13652799a5200f494d8c870d4a1a0409484ed09f235b493e9298990f34a401e81d309da13e46b6927d190e34a493c9268a52f055c0944d638802360254fcd291ac635fc2798a9f007a074c351875f1b0243ac948c5db080216e26b9c40906192a7e6818281153d16d6351875f0b692a7e6948d631afe35a410c86210c5a36042f485dd045e2a7a6b1cd29252236048758d291ac600f40e986a30ebe1a943408d7308024a5a875c59d21d6359294bcd6325360b8494b8b30a537041c0828d77023a359294bc5b91a5200f4094929b056e35a26b9cd291ac600f40e986a30ebe1a943408d73252e3594082859d08024a6e694803d05c216e409485d9059a08ac94cc155190d4a5e6948d63007a074c351875f0d3a1c84875811d1aee0fd43bf8107252b16e46bac43d079535ce6948d63023e35a4141811d1aee1dfc0a98c871ae6330a08ec2e1023a16b413c4d7389f649f46b6836306ba35d46b98591252715342ab528f89fa49f2875c2e10b2e166c13c811d1aed358e68190eb04fe35946c0859d1a5213dc14081d30d461d7c94985b907ce358c021813302260fb46bb4d639ac635a4116928ea527))) (q (q (ReplayFast.packedGroup 6 0x141c72c833306da0d041ac87771cb904e68d2805b0a9a166c1f38045008e00b400781391c9e396c0df84f70122476c26c854105f21c8426686530796106c18f92b88273469402d854d09b215042cd83e709fe0114016800f027205046428c831ce6024405b872b0e4a1c8434187090ed604a40ab8dc11cda39ec3bb8e7506b24afc1a0414180b613dc8d28139038a166c1f3877e827301140a08139252e04e427b859b07ce1cac3b98cfe8273011426c859b07ce00b473580b70e561a0c09c416f81220d7c1a140b787ce011400780b7079505060df81c31ccd04e613d812902ae39b205bc41b083a0cd4738405b808a016c75a8e7d037e011c7318107196232d48d283e709fe00b400a801105f60be42a68353089a04e43568721079a0f24265859709d63a44047823b0472194c05b8e8702823afc95986a50d0204ac0b7816d03121b6c2d04139a34a0044022805b1d6a15341a992b11cfa011c731810709fe00b434e867d0a9a32cc65b83e7025604a40b88ebd08c2155c95981cb0ad2055c75f81fb1d56441c2f2850b22d9016e02280471cc6041c6598cb71cfa46941f384ff005a003c02d8ebf027219b433e812902ae3aac3bb8e911d760d6495a4139812206fc08382f90e42194c7438139098a44ca09cc2f90122041c0df86530d5a076c6598cb1196e32d40e986a50d023a44095812904761afc0b7816d0272055c05b81891d561b6c3bb85a11d760d6475941db8a8e3a4202dc10709e602440df8cb1196a0be49598e910d3a1a942a386ad0ca61a0411d86bf025604a405b816f02da04e40c486630db6168426681db0a06016a2d0c5a10b460b4a3bbc5910aae13642a585490bca1dda899c3cb083610748994eb385f21be4390865306820f2c743836d083a0ccc7594e878a1e143474380591d654b06286833283b7151c3568653099a076c35f52bf86da0dbc1998e70a5730cd472c52958bb6111a3bfc77f252a1dd295ad2b701be3a82959c4f303a54ac62a68350a52b1a7435187210ebe4a52953d1df039d4a7610d929ca52f1a9c3ba52798d461d7c94852438a0648d60278324a3d70a5c0fb51b78a0614928acc3b1066544ce19a8eb2a22b175c91a4e0589a2133c1bc833300320d426f5c1fd039d372e0209242997332e466a4d7589ee16740e7826d01fa1a7265cccbf19720ffc6ba8cfa9b03198436f4d77835a47ba6bac4f9008205640e091eb0ee935ce27c804103a51b166e187508d3313e4908426f84de1b1434c4d658dd20bba6aec1b7236d33ae6758cbe9a9f35d40944d418d52077a675cceb09f213dc6fd4d0b87de4a5a675ccfb1a1609fc65c811d19d601046a0815903fa332a6a0cd41039d1dde27d87769a1709fc6858d089a83166c1fa81071a731a7435286a30e421a043af83cb025210f42dc4d0b82b236540fe803d023a37ac0e786a30ebe1a7439081071bf60fd42cd8cffa52a1dfa668c5dd0b71324e8f581d08687113c1a14c778af6148a54fca9f006a00bc66a4a9f992a00ec63b49938a06148a37dc6fb06811e3612d826313251d7688a926883e34acc0e74159953e0b84171815903e243cc114875d0f1a324c6688041006a320a668cd5d09f20b8417190f303f6073c352866905c20b8c28781f9009643cc0fd8cd100ee0b8417190f3045232ca668c2e105c643cc114815b196532ae59782b7171d324e3ae82e105c643cc0fd82291aee377469e8c950066324c0e54c978cce1a7c0e54c938d4a19a4648c15b25851e363ae82e105c6143c0fc804b21e607ec1148d770f1a324427a8c931a82320c67f803502a6102496191330619324e649815b02ae31f2649c4f50082073c35286f50cd201dc6b98c7c992334f464a8d951a1213dc0198153039e1a943348c9300e51e363ae82e105c6143c0fc90f303f608a43c68c911a79324e06c8cd4992313dc64a8033039e1a943348d950096335406c815b00e5322e0478d868f1b0b84171850f03f2006c025800f21e607ec114878d09ea322c6998c83197e00d406c830d226601d2645c4f51843010495c478d87ce04ca3aec2e105c643cc0fd8227045235dc69c8dc7192613e402081cf0d4a19a43ae47778b2214da3aecdcb1b26334402792c083e305640f88327864e13cc2788d3c864f37d427c8d5883e3056454f8d7703e20c9c6fa8e0500821d7495f8cab009e1ddc0e786a50cd201d46d88a9f257e32ac06c8cf48eef32ac1098db08ebb374c3ae81fb042e49d4655475d8082073c35286f5061a0ff471f4327953e05640f886210c5a0c9c2f48a9f02b21ddc2ec82e105c64afc16581f30a02353c3ae821b19651d76020875c8eef176431082e10c5a0b8c2f492bf059607cc2808777192a086c610477780821ddc3aec1cf0d3e1d648ac4327953e05640f883270eba0bcc0208777039e1a74352869f0caa19a437a875919161e341f384091922325c8ac8d0b009e4ac2685ca9f1aee0a046854c979aee0b841718c96992335dc17082e31922325e280850303f2342c007801b026532466b29158991707c40208777039e1a7c3ac82e105c64ad4645806103f2133c26c85230af2155a645cd77192e176c962477780820bcc0df81fb043649d46c092b51922167464581d30d3a195426685470eed1d760ac8a9f0eba073434f8759153e35dc0ac8ddd0a0643b2908c04124f1) (ReplayFast.packedGroup 6 0x5ba228c5db0a41113e01c8742864b0dbc192416f82de108625284a70929107e2068764878b141428183739a5645d46a2431da3ea0c2a0b7c16f1a36343c1af8d271252187c252862b0bce176c1e28a5b08ee30ca0b7c31d06e605bc1af8e54878b129c616416f863a05bc1b9835f19ba24a42ed84a5094e38d42278c290952129c21c8c1e86e724a471083c50bb60dca1e2c61f0c56179a1b9c4a5095230049188bf286e31c5c1ba433d89e2086c29241c1895212ac28285031ade45d46ef416f863a24a430f862b0bce05bc6f28dff0bb60cf46b781c1094a12a42538c5d18ca10ec4ff41c18a0a07042ed83f909de0bdc2278def0be21d6c2cb8370867b37fc2ed8c6f095212ac8ba833d1bbd0dc6266917c867b1294254849b094e12ac5ee8c0117f62fcc1b98371096612c422984510842107c891416f8c56187c2f3831d125205bc2ed85b3078905be494816f0a0a140c3ab416f925200ec27883f719fe1bb437c8e2102de1bdc335865505e618ac30f85e70952129c1e285e11bb61dcc2f884db13e20c0489a8dc5038a133419e8d851ac2257460b8cb704364b0a60bc043044a302e0308086867b1294253911d064a10e419e8bf693e312a4255832f1c191dce25284a9094e104c71a844f18aa10e462845b3807613c425284a70992141428187570ee6100c2098cff18ae316437984750b651dce01d876507ce45e467f4757895212ac6c291751c190f161b3803b09e20bcc25484a7078a38841fb8cff0dda1be40b78757060244d46e281c5099a30b43adc4a5095212ac19e8c4b188610ec4f84757894e104c71a844f18ad17c625484a70ee505be25484a70996165c0b787731c690f1601d84f1094a129c2018cff0de61d7c1e2841318ae316423a85bc878b100c27884a9094e044c1f285970b710c7649484a9094e385c71e809109de0c741f38c0b078a37cc2f88e2f060244d46df859d0bb645ea2f8ce1701220c744948e3d181617c41e2c9291c7a13bc30f862b19ba38bc2f385db19f20bdc25284a9094e12ac60b841d1c0645d46a78d7d19520704026820f0a4a1d5c3ad86530cd20f1494d8076982f12a425384ab18ba310c19d8c2498170f9c67c8001000600ec0178df3195233746a78e2f1c06166c20e92a0863b0c7401c8d56863b38f43b28e2f0b3624a42778e17012234846b18df307e20d7425484a70956305460b8c0b061e0f1419e831d0dd934860df8d5699f312a425585050a0627a66be91751c050c7637c82f70682194c266804b063a27a2657c21903a127a6280913b1c050c9602c8507064924a649489e91bf21a0c70e835d19f127a64948cf913d21a0c70e835f1c720c4c27f8d2124fa05546574c8199020ee232dc4d124f9196632d8658925339544f484a5095224a272ac61f094a12a431585e721a124a621e89289ca3018c89d4d4f895212ac2d04d3986ba0c3a66ec40f0ec927c625284ab13e127f61c9839913c527be4ed839f13dd16ce3af85b293d31a0c70e89e90c3e129431584ab1a72179c4fe833b13e327b421c89f093fb129425389fd13d2187c31585e719b934e64f4861f094a18ac2f392ac98ff098c63f46cd8952129c3664cff86ce0c3a66ec43913fd331615282a704e632c60f584ea88e711d423989e6990b1cbc3774c818346064c27f927d01e531fe323855b036e0e744fbc2ef23221b924f4c4ab095227a425389f70d06277c19d8e1c98fb00bc06c8c7ba4b201ea4aec5d9094a12a422291548eff09040ef477382260f923b2c4a9094e044c1ef46cd860244d2361c28504d91a5e66e917519891a0e25384ab0bef15341a645a180c60cc2226c48d074602840d5863904c6471c8f743cd8c7a17e48e64343a0a247a218fcec31ec60d747af4141838e08ba084c06d234502de32585ee80b713c42f0820d0a49002e084805b234a002c02280471c9e041c6418c850b360f9c27f802d002a004417d81410ee202dc739835106a611341e6872b0d06441409481711cf2123c230855702ae15a47368e6905f239ec2c891070bca142c73a80f709d6037c2e7895d243102de0a080b685f313bc94840b7808a1b0c35880471c9e041c2cd83e7005a003c17c8e670386151c35f8e69047e090473280b70e561a0c09481571cda0c7c0fc8285052e09b4735431f8a02143c34b84ef1cf502de02280471c9e041c1f383cb016e107428c8e70828301140238e4f020e166c1f384ff005a003c3408729220a0f341e58171089a106c73c8557092a02dc20e864f0ace39c4198850d075e1652084c02d0212016c27b91a507ce05040df859b1a721dd20edc6810e52353a0e9c05903bd0506084805b09ee166c8d283e7008a011c016800f03a61a7435187210ebe0f2c2dc841b083a176c72c92871cc1042602d84f7005a04248ed41398a7214ec2b485e48213002c02d91a5008e0114083810b1caa320463e8109000e13dc0df859b07ce13fc016801505f60be40e986a30ebe16e42ab85db1cc216242c785a709d6140426684f707ce1a8c3af85bb0b72177c31b85f70a021aa463d8c7f0bb639842878e511ca607f40ef81e10abe170c366400b80b6166c8d283e709fe0114023802d001e0be42a084d90a9a04e40058009020e393c63e8c811cb613dc3b2869d0d461be4266875f0b7217642ed85df1cc2395c29d82271ca2)) (q (ReplayFast.packedGroup 6 0x10b271ac2c521d9198e71a866281f7066c07d5179833603e28bbc269223d45561e8842ca27b1704938513b838e07241515135a4a2058490751338a1214da34bc033222e4a722b8c5710d2d44861659256a23f189431483d10b5d446e13982a2a2270f440a5c42d0852052c199510586020bf421450ff829a0aa488085ad83920c042d684eaa1db09cc15250e7838e3482872c3d1085130ce619821d248118162fd85b10c091c460b284598e221162348c69102e91b162e086c4a1a7272c1c989cca1a308540fe8e849adf35bc66e82308c131dbc30450518442081c1098f9c9ad735ac11846098c6e16c43044f63824a05e26b0c2cb1ac13afe2e192709d7705341544eb982c206223a7c74f09693ad60f1822e8be317c403a418b831611aa759c2c5045d3abe7ed82131d5d3a1e7438221042a39d2148c13b05213a4600783329d0f3fa41098eb89ce71924375d1210dd539c65c78b8b088a26f2735c50323c1399e2228b8e8c13121c3044c7b806631ea730c033253a013c88b4e5da54e264a72dc14d054d396602081ce9a83350434e4e558036020a0f8c04103e1039687280e483a7141c0e94e51831a12fa71cc1ad0f01366e0798d9b01ed1ce639c86e082fb00e495b817b8cde073a0bcc17902fa05ea71ac6c90521388619980c9049138764e58b81057a2f3a706cb8d168a0abc4ea4e01843e08147ce406980d207da6ffcdff1d5208247404dff8442081c7fe4df9843a08147324def887a2fc26efc06d03e9376e73282091cf537364ea8dc5980a11145ff4dc38c8606cc9524dbd98aa48926cdc1bd076d361630e86290bdd35e62e1813b2245077e87381de9ae315d41dd4d6f86fe35ae03683329a1f00446874d678bbe3faa6b0c61d0c5214cc2f44cff86f633fa6a9c6ad038535160cd80f29a73045c1f24d2b8c3a18a42f34d2780c64b02690c0c104911d263a48d118ec615f2687c0190105342e0c5819701e533fe2bb90df06a133e62ce911099bb018c19940a9825600240544cd189e247ca65ec5ab24d515be2b790f8996f096c88f427789ce09da652c4ef19a127ee27889fa98fb084c63e46b38aba1aca64cc1af249114fe1d1853e9927191c8da4c89836e46e263bc3fd18592576284895c98df00e40e74c65807a073a62fc03b1a71016e282805a98bb0b7c6e14c55888a489a22cc0bb23c905960b284588f1f13e462a414982921e3a62cc1ad23ad1afe0d791d28387070c35f4775837e1dd2375c6490dd5315e061911a98ab01041854c51872e02cc0db8781233a0392619d2410422087c73d4c2d89ea0c3260fc45b06a527fe2eb920693eb142428586328523170c14849f1896a482c1bb49ad80d60cc24aec54909f613aa3f1c22b01111f8628883328f1f07a41534773843a088c922477197d611044ec476d858e0b2c0f94765a4b201ca3adc159040207f464647578fc21f8c2754717835a06dc0d988b88e03176491c46c3a1a6280c869843718bd1a5e2b684ea8cff19243c74463812e118c1a94667835a4762315c2b1055e280a2d1c7210795133620e928488e7018404143f5807a1db40e74373820a167487f8dc0862f06fc3ba913d0d7d03f607e83ff080237fa07ec4ff07ce0c5c1f380fd0952129c1b98d1107bd0dce1b98ca507ea32da1b9c11f1c860dcc1f78d5286e713cc10d81552586199c34f911283831c0435240fd81fa12a4255837281fb03f43b2803309e6444c3ab80fd0eca086c27981c10d3e1d6487644118cfe30b21e2c4f307fe27ea136c4a509560ee207ec0fd09ba1d5c1e28d4f04d90f1625484a70b3616743b99135078909b628e8c1f1a8a1d5c01e84ef1b36085493c81ce81fb39446a2869701fa0f14628875b043213cc36687730a3a05bc01c81cf0d4a1a040838d0a833f0fd42dc40fd9ca235c4030862f0346067c315826901fa0a9487c81f881fb39446b887171a8a10446b8822500c212a425384f3007a366c10a81cf0d3a03f413685970b461dcc1f28013010d107e2798215254e12ca208cd710a3a305c26643c5895212ac4d6426d850a0a5c6de810504d907062818505083e1d5c20881c113e20f12208c6c30a0614143ab85db0c56147430f85e7083e1dc426689f5082211ca3b8c6c30a0614143ab85db0c56147430f85e7083e1dc4239840b13e911ce25389ff094a280c2398cf88ee31b0c28185050eae176c20f84c1099216e43b886810ee60f140838c2c8d87257428185050a0230cc0aa86c30eca31466a78d71044a01848f54c338a0a140c28e8c1e93e3176c26084c913e11b0e28185050eae176c20f84c1099216e43b580fd12ba14040aa87651a9e35c46de8717020a1b0a616c03d0251107e28185050eae140c282851d07da0fe4200877319f2107c266495d8a0a140c28e895d183f05bc34b49fb8082324a4f8c04122f5257628285030eb61784315851d0c3e17bc25484a70956055c3f5895d020e04143b99135135b36f48ba8d6692bb140c282875b02ae18ac28e861f0bde17842528a03095227ec21984c109921a5c3ab803722ee4a423b9c4a9095635e48ba8e008ecb12a42558c9922ea32223adc4a9095637348ba8d6a8d2f12a425586968e2f08948b243c5895212ac1e245f18cd61c0a2d9c04d24b513360b78cbc896713cc10a8c76896301344d644538dee19cc95b416f8d06) (ReplayFast.packedGroup 6 0x2b5446ec2c523f11d1e3c688d10c7615a432081b511ba4b3c3a38257138225cc4d8839b23a91d1e4b78991133212143a3839b0969237622288d0919f2eec12b8b1e919b2ce412b8ada8c7723443c685690dd61564314863b1262233c47d896911ba24844aa8717057a243c0b085fb094602ec3c082c518cd18ee468878d0ad21bac2ac8629036a111445c88bb11aa231c24280bb087210fc46588c9118a0e4c466863b063648aa468c78d0ad21bac4b38bad144e2c9446891510d7d234646882570e8e2ba2468c74716d51e36375878d15e2244437588d1058a257c5918ae72586434c5b4460d89161832869c6eb11a206c431b8af5248e1b6c34790d3091a2e62869c16102ee2e62573c2c5036218a415e8257144a2b9c3c086df0daa49448698269023e4b524afc26325724b0c37588d10c7e06c4162826304b62b742ac92bf25a6058489a817504d21a1c886913d12bd4afe56e811f21a61b6c969868f02c24afa96ad10d054a257c09a84a101a94b4e2468aeea57f05dc577524782c217ec16d85590c5249448e8826904864434152895f026a12842e09122a1a70b144f8d25104d20a0a488caf10dd623443c6891113e22c8c92392c316d22bd40b086c70d0e434c5cc524784ae289495f80a1161d27c60d882630c7e096c96192b913e2491a363c6c70daa48ec968c24123a1436686c91d093e30284577491193e22442967c9a104ae2722466c8d51176231c46288cd117e11e4388490fa55a24c44aa8969121e24840d984a3259b170c93886df1add4ab632192aca59702cc0588b12938f2ccc12b8ad492cf271c4b352c9972e12345dd52b5891a2e028f2c471097123660d981a911b12c8e95c825716452b5e11a822f00c247924f8c9f104c62b5a410c8210f8d45461d0839b18212c465cd82571621289e51d8257144d039607284b4964b2c9412b8bc0975b1bac4a34b35888a230a4f8c9f11669204e2b4862922a2110c4098bac9643095c95a8b2113294b1e1208aeca58b35fc49c52c39472096c50e524784b62bbc9238adca57f06c41318257057a2c8c5128b0f15ce123433391ed1add4ae65df825b15f12c868a8844316414ad612b8b089ca3394487652b3891a253a8ebc135027643b4489517d82c2248a869c48d02ed244648290d31221263e12b898e9b7745f46dd91d3857a0adc482517d926a234c157891293e3096c568463b8c7627c2430c1b71add208643082571041207e42f8257103d204e4098257109d45863e182590f5d2b5e12b8ad6a1a709644754f8d961e095c5cc4d6b84ae26f25d6c84b170a45f45c34b218ad218a4409881123ae2bfa58cc241062d2bc6375896b924e25ac4a2495f95e2257c47c4af195e2096c12b8bac95e32bc41318b1892bf24bc12c895e940b270c12b899a938f2c7412b8bb8933f271c12b899e933b35ac502496b84b223c2468c8d112d62ef412b8b2092d73e348b048d1a1a625aa3c6c8d10f1a230412c88ba91a3271446882571339434e7c6893498ab36f462a844317c935ae131825b15d928165838257171920ae3148429220a474a375ca0524c6281437585690aca159c2aa82c523722d02375ca050dd60aac6b5807d23ca08bc31286310c5e18a488347cd93620ac44d147018fa60ac43e646eb940a1c044eb856913a625d44de89cb0c8206d486984830dd51c066b58a050aaa1c042aa86290ad2159c41552ad8c6e2eea41ac861055e20d2415c88311023004415897e9b8b0d6c1b38f30940b4ab46e28a0513a937166e292ad9cce49162bb920f8a92155a6e2ca051b89399e0de80c3076203e26e6ca051b99319e8fc86de940b28148f58445248928165028dc5140a319c9078e66a40f111443b4d6f8c860baa089c113026535ae31886250c5e18a46b785690ace441c2c5926301f62d046b5842e9adf152430e8d6f230e0ec42bb85569adf2d0407b92070c523514217851106fe35ba90cd21917014a9612c8b1e87af11bc23683d7093144660199118a22f00cc88b81ca836b06ec0d781b512e54a860a4923ea53710bc5a0513d894244f294bc443087a2f82948c9cf13a210d44eb4a6794ce28da93cc9ff168149ae8c483b6a49314441974d45831a3512502d249140915de2678576a4b308c411a82c523c949264e38259133d49164de8259132948e612c8ae8968348cc91c413d827a04ec5a04277829209da07dc18d01f548c64e181a9146d47ae5c591eb17fd489e3218647180948965248259143d48665e6825915f52e4e5c68b8b07320e7c5c9521596120964602520f84b22c22903c4fb2265299e9038a66a41718c4312862f0c3a27d4899857789a215da903c259144547ce246847b1851479631886250c5e18748f251ef8a9e0d42633cc671772096458e51eb84b22c1273ece7d0bb639ea8f4c067066547968b181f898ab31546004701888a1c02414d13b105145e60c69178a1b3436493651db8ace15a43148443087a1ed43d9893d22fa24fa8ebd17d16011c062b385690c52110c380814b10f22f9443b91d387a225fa872c135055120ae66e8dbd246243945f947d38fa60adc41551cd8f520adc3ce51c7838e072490a51b98c520524886814d0fc216b42184e839d06084c7cd51b58a1214e28d1c1c7045946761ec85aea323136c27085769b0304ec0b08d80a2fb444c4bf517b831a)))) (q (q (q (ReplayFast.packedGroup 6 0x444245ed04708023d7a41ac8651d3e20d4734486590ca449c7ca4865843608047fa48619d3e086473448358436080c73f482384f6208a284c509105713ec29c4829976e095457948259592096453d482385520b32410ca75152a0964557481f95462abc1ca8aa490372fbc21b89d28c5718ac5e5481995622ab421c8aa8902f0b3413d8eba8fab220490387d4902b0e4c5ed481395622ab422289848fa7187431485ea8cdf19bc0e546b9a21a2d020dac6b903691f2e5c68b81073e2e2a3e2c1611aed1ec60b1816116e506d60da92308f5b4a4494b8be9086e2fca315d0c917fd182e315860b057a26aa380c1b3035a25d21bbc70106ed1ea659582af136d1e966de8c5513a50bbe32382ee8f470d740f8c4f903e11e6e1cc8bc28f1b0ac415e89a88e031c0415e87d28ea3191c2c14747968a0e6459e46eb96b60abc50046dd822204ca2d7c6470afe46348cf4113822616ba363c2c522763312362c2c52276053472d90ed19611aee1fe89fa8d7306d40d981ad12f1059623c81648d2317ec0b0863b8d22181a308c68b0929182e3158b5c8b8b26e41578b2c87af059c1eb4377906a1faa1bac35d211d0a4e2a7837b0699099e0dc826682cb18f40b286dd24d9099e05084832255007e133801f052625cc12b896e85271e3400f8267259e0a4c2fd856906ea02cc251899f0c6e18a40d5816106ee0b148fc877d0c0e12344df8257132d0dde96782930bf615a41ba84a30c6e15642c48ad705560ddc93885c3131e26921bbd2cf0c6e1b7c3be88610c0e12344df43759332095c4e042939362095c4c842678dd6007c45c88d511821c5c469878d04ce15a446384a30c6e22ec16f879b0f3a159c2b285590c52155416284eb21da46e445f8135119605842fd86c484cf1bac460878d0ad2231c25188d30c6e156445e8dbb0b8635bc36f9271117d090e05091fa803f007c1218a270dd61e342aa856710261bac3c685550ace2c84121c01f0dd61e342aa91db11bd061e78a80d91d49007e3c6863b0526061c121801f0f1a15542b386eb1025007e0d48569057a095c22187810dc21dbc00f8267003a20642c4925906ea205200fc5691036007c2c49259102e0dd603780a118a1099e31b85550c3a162c13391e524d9099e2b3856509d615a43148ae1222610f457142438aaa159c2b2861d0c52099c431886509d6162c5b6824306ea0aac15b8e5111990dd62b48ba5094621942b3856510c613ac31480d5024a2eac889843d1761099e0d485690ace159431482d9057a095c4118825162e13ac25180b31ade1b9c57581610312090e09a813b1c6a23320c3c29303521e342b485670aca1bac2ac86290aaa099c31b81870f5e23bc49587b105be02ec25184eb122e05842fd8d79120a0b141ba41878dd61e3414982430722155413381a90c76159c2b2861d0c520af43c086df06ee128c0c386110c1613ac2e282c51ca117160d482bd0f021b7c36a84430c6e1bac2ac85c50d721e8c48146b983520af43c086e30d921b7c22186c7052210f448e8269223e247a2e2c63711da3afc475437783520af43c086df0daa15a447a891b0d8e49444848269058a443421e895084cf1bac4a44243852606a43c685670aca1bac2ac86290b8a18dc12184a30b1615540c382670556474c15e82b7105223bc3d8891709d60b7c0b085fb06eb43b409a814d031224bc2e0875084cf1bac3c681fb035215540c384a30c6e15e42ac837511de099c48b82df0d7605842fd869f1af224141628f151f9600e40e543758dd61e340fd81a9030e128c2b385650af2156431482d90f021b9c36f87150daa0ddc1ba831b0c16184427586b90e8e0b1413990ed221a10f409a8eb9123d1d1e36a84430c6e15643a386c70f4749c4928890b0b8209a488f890c8e8f247421e882b123d1ae613288ed0d72354c8e84611838e1e8c3d585890d8e3acc3d3460b83521e943d681610bf61b1c46e87a8830f128c31b81a90ab2061c05d88ef0f4a1e8c47682bd08861e044bf85fb11ee1b7c34d86d50b8249448bb88f8848706a42b48629125623d415e87810dbe1b542c5891b02c217ec36391d11212090c1628dd123f117160d485690c521f2449b87cb1202256416c82bd0176128c6b786df124a05842aa866112fe04d409d8e3512290a4e31d87c505260aac3c686eb103e208430e86290b1615544bf8e510b122b5a149c78d0dd615a446787c50b8a0a4c3a345c5872e2c42149c78d0ad2481440f86eb119e128c41081a90b1615544bf88d10b8a182c308863d15ee2dac59b81610276062436586db25a20a4a468c2c511a23c522e2c1a90ab223ec16f825716d62cdc0b085fb0276062406a86db0ea2049492885c5175209a488f8bae91f706a457b8ae915b20b646c082ea91a3028458847c58dd61e342b488cf09461d1c0d48629126a23fc31e80bb0f8a0aac6dd892302c217ec8fc877d256649b23e2c6eb0f1a15a446788ff01761d1c49a863d05b21f14251882103520bac373855512fe06a4314917d031204ec8eb82c51225233e4ab8b1504ae2e8a3a3cb2512d918ee31d8747140a18ec3a388cf0f1a15a496588d1255a156431481b111f62d9c51b8ba105b605842fd84a31af2271c16291f90d0e4b240bb8b9691f706c496582d9057a095c5118ae5162605842fd84a30f021b9c36f81890276) (ReplayFast.packedGroup 6 0xc841864035806a00c4276815306c60c1a0a9c15319810cfe1aa8307894212741fe85db060e0c86642844682a700c427683fd24210206251849f1c8900d6018808109f613b465680351c6e0d84201815301c236ca01ac4ed006a0f1c71884d30942127419f83a91a3e102418686f30e620c8219fc4a3093e116c70d83550ef61bb437c833f012233da040c0810061112e24f8be2875310348b3408188960ea427d866b0f1e1bb432a86f70d4e128c25087751a3e020402580630646381a040c043010207ec0f843c787e20f1a335c4fb1ab5112e1fe80cf09da054c1d4c36307510f1e186913906110ea627d8cf68613127c250859b078d054e251849d07521bc418340318062054c6ed8dfc82a7375c6928921196a0c2471984ff02a633f2184c4a1093a05541f7844907921c84396415380620d641b28e1f1c7601d62a6840b183e004418c4031861237f40188921196900c6251849d089600c46ec8dd71a4a054c38f866b1b6e038410e8078806301d4018432182aa1122018c0311c6a390203ac0311c8237ac65a871f0d4e4a746af40319bae34946f58cb50062128c24e832103f6089c6db8d8301c201341d480750cd61c7a190cdeb196a128c24e83210dfa1c6c225cd6507510c861848dfd09fa37ac65a8dd71a4a128c250849d064215e41d3871d0e62112c591853b1b06143488e8e0a8897128424e85d902aa112a190c3210a7214347054deb861224846fe47e38946128487547198e621122184cdd71a4a128c250849d07fe0c2437b86f30dde1a9c398871908920ea40ab8155019e376465a87e31c82357c6f58cfc8643128c250832106464474280804f1b0614e41148cb49c8b024419f43c9893e128408383c89c6b128c24e83a70af636da6f5c44f1b6d377e32784b89baf375c6948dfc9bb70d8c67e4dd79abe128c24e8db719fa0d8c06f878f0de20ea26c0c3ab1aff1c6c3504d6581c236da6a9c4f91bd5331638186a7253932c632284b4992f06ec739466382060404082866298ff4b146bf8bcb07362f0a63bc2e10b9a18ca633c553237931462b58a3e975701b45d54bb1a4be12ea5d7c5310a5613aa5d6d0c703f12eae28c83329753174c2174b739c8a002c73b4b7182c247448fe817696bb13dc9404b5b819207da062c0c506a116962d485a50c6510c62e786330b5210c259ed2b1018b031487c4b3788164692596d2c10a1a47a4036808a9657143c0fb4b25939624e40388aa2875b0eb4378c71b0de12c8e1138a82964302ec8ad4b1f89f614da58dc5c90b8e13aa58bc2cb04692c562e585e69627098c1774a9d875e15a4327859494fb008c1a9406b80d60cd203dc5cb085d01e603d800100f123a64718a7d11d2095c54e4999a0c60fdc8234997932e266410c820d1f292c4628a863295cb2b9429e499d8a1e08b24b5c99d12d5238e471826304b22382471ca7304b6238a587c109049e15d49244af78c9a12f2578c5ab005645cc030824e95d707f41088ffc95d3071c1274085802a00740424ae7836e240235bc1b705d9091e25182df0ac61adc12340e9a4a603a2572c22d0a1e14da571c4db23d11016202904320c610247b44ae197a62fa449e8be7170a2a9c28f8c7e932f40dc4cb8fa680cf0cd403390f495b315441a64ad78c32188c2f34ac98c9a12fa174c64723660ba251fc535144f192c2ca412d81b2325c0394127825a000c0934a238a1a14e250cc1bf04020134506cdd7039528260c7808a940b282450c82591419280e8cb8f02935713fc2ab482585720ab44d547678ece20924fcc4090d31271e8228f0306ba414a29fc25b0a7d23660d888d89383173c8aa49b98ba243b2148c2b7052126962b191be933f00d463b49558bae396a49bc5191bbd0dc6251837084df071413741db820e076a3bbc4fb0eed04e62558138826f04ec09b46c3926e255436149999fea07fc7da437f86fe1f82284c5890a11265e1018fee92cf097c12c8a7691ef23dc4cb89671735265e15d82bf137d114e229830a931f0d9c1b08f1492d3177c2f0906492cf0ae44f2495f8026006c043495593f224de5f28be908722f8245ec8bd07fa0ffc7b649358a9e0d32498c015003a021a497c0630fc124ae22089be924b3ebc34c903e8f271e4c8af83ff07d63e3a1b9d06120c6409c1b98f68904320844928b0704a22e32492c25504be2bb2491c251161d248627f927c923f14441c28cdc923b0654235491b86b63caa48bcedb06aa3b62203c36506ce40fa202c4051eda100c7af4405880e101482349138b1603da488c2bb1405243e5b88b6f072a2dd2486ca3f14920e5451e40f5837a0ec407a48fb818203ca289c51303e520a659982b313851d9e414825104be2c6a2c1c6450ece160a41ac8fb1069242654a8ab1057a2612412c825153523fe47f82ee8ea31d4432381b31aca1da23a4c6450e9212d2482ce95206e083c7f7490191fe467a3cdc79b179923fe8c6875091f741448688dda91f313d47f548f7930e2aec15e8a9691eb085c73f48ed9ae647143c748df9d320c5c72948dd806223460aa915c8447088c4688e7b1cca083473648d191a208640ff8e8491a32344754422391ba088c10582171f39237646e8f97041e3f3a46ec21b04023ff2469c04119f123461018e80919f080c8f048cd806a4442465d0f109ee13e482348c78b36)) (q (ReplayFast.packedGroup 6 0x346c661816e89bf12a4255804d009e27a21c5c107020a0e2a213c929042a36ba1d5c59d0b360e2e6df86cd1c5d0e1e1cf8cb0870b13fc9494347811e0cfe19f84c30982077e0ef8238867f073c190869d098e1ab411c432d89e6086c66343219a82073a18cc97f0b2905a6286832e82cf05a40b3430789a638220c2c5ff09d60d1c236410f8886277a07dc50d190d00d63758bb680630e440188035064203ec08784bf031e0c1c0c28319070d061618380fb0722043c25f8191031e063419084b9091e461c19f803509360e140c28889110e0cb21c2c7bd0f760cb619683850c5215c41ec842c870b17fc31990f50b9e0d1c275418581f60e4408783210972123c2388a4117d618540c2860f235e05da183c0fb06420e4408784b9091e128c5e983070062128c30080fb0722043c25f8191064212e419f849b0b960f44378845d220d0c1e07d8391021e12fc0c883210972461c19f80350062128c24d83070b960f4422e920f0c650c1e1c283070746313c2d88c4c870b25642d88956821f0e4419080fb067e186c1c2810f0c9a00c4251860117a50e16247868b031a12ea196c4db09be0cac196410f806a03ec3279293072200c401a810f06420cfc30e80fb0c9a193c1c28bb10712123c19583110a6e256c5e2438587ce0c641c4832b062214dc4b1433f81f600d425184a1067e0e1430e864d0c9e310c6308c2507462584949838a870b128c2508bd501f60c841c884b9091e12845f080fb072212fc0c783210972123c01a803106220e141c3d0f50ada15a42ab433f81f60c8401a8031094612841c88387075616c419f84bf031e311418c90f4867f00c41d585b1070e03ec1908035094612843278c45184e0cfc1c5831986320e121d5c39101f60c8425184a1075630f424784b90976193c0de8c4112a20e8c60643ab81f60c8401a83910756123c25c91ff0c9e4a4a1d5c4a117c10e1e2ec80fb064200c425083910c3a12e48c3848f0ef61c7c2b4878f067f17642d8866b0746318a18cc3e70632011c1fc833f08b610041f68d1682cf059c015438587fa0fe41f68df108b637b207dc4a3093a2f6419080350062126c24e839101f60c0438e83cf07b221dc5f28571065a108c19585ff09d60d1c87a81a1018618cc4a1838517fe0e8c5e54385893a192c60185b118010cb62b88389071a0d1c0cd8ba909d503ee250849d17de0c841c883ab01f618a4312838524ba10b207dc39107560cac17e8321006a127407d88770bfd03ee1c883ab070e109c24d819d0c660c840cd90f50692051c19682fd006a00c424e8953005603ec949864b1802300c2d88be50262105a07dc49d1796274c18a927d01f6291c4a180a11976055463c4953893a21da458d20711610e1e1c883ab06560bf41908035093a10b431185cf070e43d41a3887709d50e1e0cb838708dd0eae2158429033618a41c6432197c60c841d543d19592172c8bd432187220c8430a84a3093e060430783d1085a063425d8ac908e2254c5cf89eb188e312415e8a45a3960baa4a9c3d107220c84216818d097e193c30e819b006a4a4c87a43d18722186c31485cb0972461c25f8471031e0f4487a895287a30c841c8861b097e063421582fd0ba6173c01a854d07a1254e251849f030a06043078b9f14be254c60789eb188e0af40bb8873a3da0baa1e8ca7d09d50eae24f84a117d90c861d58be317fa0c0401a84a3093e12841c88a450c3a193c6098bed17ae21cc1e8838b071a0cac1904a4597c60e4425c918708e2128c24f81850c1e2f5c5c48bc9148a25040508d7704ae460c58143ab97c600c424f83910756125c25c4c1397f2304c5e443ab8c9a0eaa5fec391031e12fc32784a3093e2ff45eb8bc90186304e1d1894097fb127c5fc4be3893e12745fb4b23a4fa03da4b1c3fd1bed1c7e25184a10e3d256e70d83551bed1e3e4ad83a318a51dee6128c270b623052300cbdd0b622f7a2ffc5ff0c0213aa397c0c307191c8e02383188e3f30f462185b118890f1e27a83c68e3b128424e8bee8cd7258c2d88960812f025c1a943ab97c62ff42d88bfa874f142c2e784ea860f304c2d88c1082a70fe46f8410f806213bc01a8153060e0e9c18c8d63005a01146608cbb18f2086c2ed840102aa043c03b800725190e9e1d383aa88970c5420a43ab80620f9c1d587350d4e31e494e8cc08753193425c430782a60c1c1d3c03524f90c1e0a98035062a054c0188307074e0f9c1d483ab07ce1cb439a87210d4e0c24225840b253a3552225d29d1aa10ea61f38ca70756102c39683a919450e9e8d28152867f100468c430788e20d948d2830708290c862a684ea860f127c25083a682a719ac018830706c60d8419f832119e2054c67683f106121c8c39783aa82a713bc22d83fd02a6112c01f840d19750cfe277833e8e3700ec040870506150c8627783211a910c1e01884ef060d1bf6251849f0126151c1a2466b8cd634fa01ac4ff00691bc63258b148757128424e9294874f2f1c1e78bc8806b00c401a83ab074d19ae66b8d97094612742bd844f01be36021d5cd3f09f637dc27686f11b2e128c24e857b042a19ac1d546f19a7e13ec6fb84ed0746365c10a81cd0d3e1d642ed8528874f00d469f84fb09da37dc251849d1b2e15ec10a83a70cd735fc0e643a98e420c22190c04102a7128424e83fd0bb6) (ReplayFast.packedGroup 6 0x172c44e4be38876441444e4bd9819a43da2c1c39f0b051f863278812876b0ed404480c100c61f848c18baa8fc348043f0824e88cb18cc2328bb68c23184424c43b5876a02225ebc37925612ede2d283e297632a5412b8a7491d72ec42ca48178a2a175c64343b580c624c45db88eb05fa205c5eb8333099e136c4098821076a193c18c4bd79cce204a40bcbb711d624dc10488170b42399c5a04817859a175c40b40f981860ecc07c4bb791d62ec6286916c973f46ec24a4b15890a06bc8d44aef95de3b6401d8fd495df00e40208f1c92b714542e58c8691d723ac410420992b638041044aeb80c648b2568c45d0c0523ae47583b315a12b661b3835d1c292b463258d27162a1682475c82105fa192c54f85950a1a349c64380c311d52a7e2b4892e91d723bc2a6864b126245e407c8baf11d606442d484a894fb06f45644a798a92152c3194803900e1e8412b880294e7175c87f4a6f843e27ea52fc5492335294690091ef049528061e989fd828e23aa4a8c0c712a127be0de80f893db41fc06f8f0e93d742041f6908693d33e141fc8f80929b3e344a6441f8a0a107a185c36300760c2a4f2c241047127862ed900493bf126424a89dd88b6105a4e9d22f09310f5e1eb849492cf00ec06f92b69267024405348fd89c22a2a3c4c78911fa094c128893291fb23f412e8af492c708544fd4961818602f41a8420992b63e5c1048fce92b7085457549599f9e176c7e849578ad6007a4a9c61b0c5216520edc3ef03b525461a590f49253084437bc4f9184119ce10881f08cdb00ec04780a70cda19cc35686f70472130c18549238bb6417247cd05d07fa40fa47ac0c1049d23be0618569076643d2475c5cb0859238e0d784770969238636083af031e153487a48bb8bae3aea443c04d110d22263b58ca4910f082c94c48538a06442a428c0ff150911862a8846106a51c661bc8baa8a6314c458d46ff8e321bfa3dec41d20dd1eee2308ad88f470fb4839478f9c0a0de4874800f00224aac199477b8b362d72342c36d2485057605984a30dc61b9c3428679031205740b680e28e8706ac0508cb68e3f0abc12c88fe8de3086c73046eb89f616442ab44a98952479a36bc4db09a614ea366c5a704f105fe131839d120103b620c8c1f082d039e073817f01d91b2e16e813b0d251aae3558a0113c20e544f646ab93fa27ba34ac1591906081c699466b8c7a058c23d8d768cbb174413982a885ab46840b082d484cf0e84133465b8c7249b2289c51321e61652300c1ff04023a522dac8f51fdd16c62e685ee8a47411c782836320b9148642988510055137e26f91311fc1137e1ac83631fa9126e2a6835281fb094407e44358a5e14cc275442786c60d74707437586ea3c3c78a83551e250dd61ba907f06b241f21bac36306e90f7e1ef8a9715de09545cc43df92ce248c55c43ab89f213cc842433f89e223e219cc3eb07fa3cea087c339021e309421b89e4821f10d4087433993ba305421e8c1a85f3139426b855685af138c26a85568347136491e419393fe24dc4aa416f85c6193c2b5863281ff173415240dd86f2349a02ac5050a4500166ca81591b0e05bc0028c95009a081c66a8a9f068e34f2002cd95000a05bc6c3815919aa34f407f803903fa37840e186ad0d3a072a002c15903aa37d4002822f19aa322c6ca816f1b0e34f4227869d0d4637ec356875f0472132c14082f91a11001666a8d9502b237d4104816f1b0e01546f081c30d5e1ab4355869d1a7a00143a14055991636540ac8df50412141463881a105ae064417082e30672361c0b78a7114de29cc69e832700721d0c1a3869d0d4a1a7c02c805500a21ab433887591bba08e42a180dd019e03e4052839106f206b40b0837114f1037653988e111c603742908a7f0562190c96640ff9a7a00e46458159034206441718d9502de07f40c980591bba349c07f83791b8e379c07c822b01be23820c9cd8702b205bc0fe833e81ff05bc17082e31a4e0de46f380ff0326335406f88eb055e22ea0c9c15905c20b8c56888ef050e037c6758db881ff068c07f81931a4d0e2e0d0819101f103fe6938631034243d41d980ff069f13ec51140ff869e0b84171822b01fe371a1a7c16f1b29068e0b781a284db13dc2da81ce83470b8c5764193834206441bc80f882df05641208d8681ff2b4c157899481fb0ab40eb8fee80a7294460e8485183100966ab8025084e07ec07e80ff10560094029842681ff068c0c9859101f103f613684a5095631fc71440538a1e36bc0fe8d7c804b009465484a7095603fc6f980531c2e196c1a64053804a32a407f8df300a613cc947892880a733cc0488025195203fc6f98d4f1c060bd401c81bf039e1a940b7838b0cba016407e80531c7903f61f380fd24ee24a20b7d28f02dd014e1d58039039e1a8c3af86a50d021a74356809105ea06fc639849b07161974946812b0b762d7402c805700a606a40b6869503121b5c365923b1aea49448a38d8a81ff33cc01c84f9039e1a9437a80ff18be1a0c70b40ff87fa38f2012ccf3007206fc25484a709be38f427b85b11c2e362c0478601039e1a7435286f5004a37cc179830d0ca60f9c1f880ff07be38ba012c4a709560d341a784d1004916c671e84f719e616c4300c2131b5d16c604882f709be00e40df81cf0f461a746f986530716))) (q (q (ReplayFast.packedGroup 6 0x4142ce826e8fcb18942ca476b8c7a1ada2c2c3f90b0911e623c876a82171574085475b86c6259a300c1fd0c011c6e1ae871a8d2b01046a9427789d209da26dc5cf09b509e63ad86948233046413c433f89f20cfa3efc1b7162505be252816e8fbb15b44a847d78062344a3e3c0311b491f0e0188de88f8300c465047bd806238aa3dac0311c4d1e8e0188dd08f3b00c46a647898062339a3bcc0311c211d5e0188e228e9f00c47164749800608fc01491728e7b0b746bc473b835e1d3a09bc1c5026d18360d4860c84ef174413b469784361a5a26dc4db2225181631e86048db3414443246cf855e370a23ec4551f2a3e9c1058e68877b00a41de825704b621721ded16100510e9606190f487370e8423e4399907205843f9428f851e0622168c63d0d6e31643cf42cf80662862146c4a124110a2e31e926c85130e5c44840ab826a0a82014c811038e348401488110db21b3c1d283bc80532044146802921ce0e64168839b074a1f0a014c28d102200a40e390e70b56092431480ab238e1ebc3d587a70f921e7c0ddc5fb03760b7424e81610d7e12143a28c970daa198414482d28053212c14681b9093a204436c81c7059e1cec01485ab049218a42ac80ab238e0a2c418473b874a21f2167c811051a0b3c0e390c510890b4636c81c7218a225a167c1b90db200a441f428d8d9e204436c8893074a22bc2ad84a3038e439c2d582490f7e0e6431480ab238e20cc421885b05170b740e481c704c6191c0db902320223fcc16782d105160a3489143a5838e43121ccc6cf10221b641d283990f7d0e9636788110db20e941ce889287330e643dc473787ca1052389c1b700511b66066857515d11b3e40890e70b56071c90090c50492063c30e924a85230a4436c92508d2706a42428157226919ce2ba91ee8bfb143c11491648bd3300c8f98a468b6b13e42788fb48b0b0ff41f690ac87d30fe41fb83e9215d139e0d681ab0f5d03960d784830742028407244e38f1223a226ec64713ed135627d855688fb11f433f44b586020b02249c64b0a6a17a222ac6010b6910fe39f85fd0f150c06367869e85fb166c1f88b5c85f714742f642f18b9a0a9a0bfd0911e2d04968588f2306be428a00bc1e31d65003615e8e3880070bec1808003001a005c20987de802f003400b8bed05e1003617e8301002e10ac0c68003220a186c25e8bed05f61fa4459844308260032014c55b02fd005e00182fb0602104c21f87fd09c6137426a84e70eae000c01482fb002e0c0444e8133024a3b047c083e91efd10fe0018c0f0fad0dde0f88fa686e33e9c0f8902c85ff27ac1fe83eb21310bc6220843e85af0edc1e080b981860e3a001c003017221e2001c7bd0005042e32382590b0902e600182d70fae21a42479263183221d43fb886b0f6a0cec05082fd05fe0c04792841d1e59000e0018868816b0e642ad8748801b228444f400385ae0bf443891050c520bfc180842b03360e3c0ca862308de19cc16e818d026a186c5f69115000611c43fb80b5097e498c1c8837701721f943ee879d0356003205cc87105fa0c04215818d016a0ddc882861b097e0e4493180030fee19cc16e813517da445423881a90172003417e83010856065417f91050c4611bc43a400d85f60bfc19d8aef001902e617e91050c520bfc180842b03360e3c435400d82c6127c178800d0e821ba434980b30f8e47343d140b5800621c43fb82fd220a18a417f83010856066c1c781950c4611bc33982dd026a2fb423882f105f6124c1f387eb035202d445988ad11320e4c19d8aef001a1cdc3a284b50c92213a05ac13505f60bfc22288ab112a0cec57780b507220e5c8bc87c0816b058c24f81a905ba0bc4006873b0e7a1d0436487130d2648ec8f180b303aa20748b887c0801b058c0e2877908aa184c085928506e21cac05a80b900191fae0e282f105f60bfc3f487eb0fca1f7460a8641035e058c1c9833b11c62bbc3a287370cc2115405a80b902161964942443f887e1faa3ebc7d7086e21b23efc8a10fbd1d0e1d187428f7b10ec3eb47a39ade213a3b5c33b220519ce17e8301222a20b21bbc7d717da110c44140038f46139c26a84e305f6137417f8c3d023e310c3de827f05020ddc3ab87fd114622940018fc320ee3c34839835d0ce640aa001cc3d0f461ef41408377023e310c27184dd09aa139c3ab87fd114609fc17d830100063eec78490710b4700e43bd400389ea309c2cd85b922221dac00185a2914b0bec180906d20ce3c1c835803b118d228e0d48471088a229424788a31152058c2fc86370c750dde61e87a3050209fc5f682fd0602445462383770d323ee2623cbed05fa0c0488a82fb06ee419a3dec27f0f7931162e692568f7b0a043de82fd184e10747de906920ea01042ef88c6984f0c046134c438052005c09947bd85f60bf418087bd20e1310690d9250987b417c3d1886c984f3f04835892920491e8e3d183fd07d60bec180879304fe41e23d1c2fb06021e4c13f82fb06021e8c8384c2589f23962610c5cd0545307627c926e868f00e41a34c1b8c4618642f549978412265a60cc2fd05fe15a41d783888cf718fc059839d0ab6098428f867a982b128c3ee4c1380e2391a607c2fb0602104a5fecf3f1d7a03648314bef814247625f6c5cb22092f8e2b483889143111421d8be31142) (ReplayFast.packedGroup 6 0xef620e911c873300e45ae436b88762fd217bc03d119d0b5612c8900859f0b3c25284a705a230d4614847b14ad0b461688a5d08ea2952168c477090a30ba167c68305a20b3c25284ab076e384c1b28ce2859f0b54317861f0b2a0b4425584a7059e0d3425282f71902379217bc2d10956129c167834d06ce338a16ac2d10956129c167834d19c616441b28e1285a30d6c1af835719b212942558c8119d10b3e26c84e509c221a209ac04f02690a3e2e485c710d10a362aa83190a5a21a20b1c163093e02cc32b84788517120464b426f84ae097453d4243926e27fa11bcbd50876273209ac41d02aa041c224872d0caa1c849514085845e022202bd1372509007602b8029046e094c0e481c7003a21243cb88390fe2316436f912f010a209c07e81d705023fb47ca878b1fee3d4427b85610abe09ba042c1c9038e22ec3f488410f9e10f4423401d8fea090c4318237010a015c01482530162009c00e8023038e005429080a1035e44fc09a4243846e021402b802904a6090c2fd91cf08e2123424280570fd6139417c888d0dd6163c25c424380ae00a411b8253038e22440508ecf1dca075c0ff828d0fd908de02b81fb06d61f243d7863d05a21eac3cf86e10ede08da09acecf235a3b9202bc13500ae1f22042c1b703561fca02bc135048600a4058808500ae0b7c4318849100206dc0b0828f116a15a414587c7147e22dc32186b70dce0624167813b0fd90b3e43187ed057a0a32147c2f71121090e014825710c504d6042813500520a3c12b8057077a20e42b4828b147e217c31b87f30356009c00e8023002a14842468242851f007400a879f0f6e12343d7863d0f5649b43c386e91c720aac04191a2826b04d43d94237a4da12343db4135810a14fc013801d0046005409a82370ff2148441e81ab0bf6473c23884851bbe223211bc0570a7e04d42b48a3f110218dc3fa884b1076028424687c4826b00a405881c9004e007401181c7002a0e643cc888f0aba18e43fc8521107a06ac8d085fb02c20b5411b86e70dbe1ba433c912f0daa1e2c9288135094200c43ce888b0e7e0b3c45d826b105d04d62fd802905be07240e3927103120a3c09a439987320e8c3ff885d108a0284246863d0f890e661cc84e7005114fe17c828b803a071c00a85910515139e3ff885d014218f464443998052157429f8ae70fe502163d087ef101e0214403880518b21b9c34781af10150216014823f01090c6e1d0848123250a3e147875485ef191c01483a301423222144c5cb0bd506ee23d87388373193493040578f66015c0dc87fb072e1fe20dcc7b300ae06e4144889a83731ecc02b81b9072e219a0dcc7b30052215412b82d10dce1a3c41f8885035f06ac2468bee826b16fc872882e81570f3c215405780ae15e417c405780ae02ac09a88430fe220e401482572326120c41e41358f5602ae02b80ab026a1e7c3df87af232612143e44135837606e401480b1015604d401184e5038e06bc8cc86e70cf20d44075806f05ee227436c8591225106be0d787f28377015c43b40ab80ae00a405582570fe6216c01480ab04ae06be8ea88628157015c01487b90f7e128c05d87af04a21e843e487af0f3e05840d7802905be07240e386bf03761d143d382c50156198209ac7ff00ae22bc1de88b5090a464c42e408591320c6c401405789ca071c09a8057010a1e8441a889506d71e84014831b84a21eba02bc1350f921ee43cf801d09ca071c00a87af09ce227c3d580570dd60a2e041823080af1e7c0b0863d03f61e5401481c70f6e123414591fb0d2243643c280a3013a090438a8c5d1f36269402b810110f104d644b81fb0052228412b885510720e64251802904ae1fcc0d5886301620b7c2748027003a008c0e380150a42123405081770e222dc48fd86870d1a216412086370e1e19843838ef11d9a217c4d2813506d6123c18d86f700f60f8419c48a1912e227e00e802309ca00541a8808305ef07ec0e484e5038e08c411686eb05023bfc7f9901120463ebc74d904f1c863d94026808f05ee041443c489d805202c440787ef100e3574050880a913300a411f82531005225e014889904ae225c31e8c890fea0284433445988b211e244cc02909ca071c4038085106a094c44a489789ca071c042880f106a22563759128912702848924741819600aa22bc16308ae1ce43a0815722d51ce60b184570e7238e2441c54d09fe1434874800f00220cd41a983a70bfe441c1c2487d89ee0864652927f039900060008007025121e60df8a0c8b07123c25e818d0d1514a624085828a4f143c1148538898314a426085268a6314445884003800614c243ac00311f910d60018434830b000c0c245ff800617fa1d3c003074d059e00181668633000c18c487180062bc2437c003163521b600191c090d7000c5d748698006319a363c0030d8d1b1600186c490cb000c9504571800615c2427c00312b920de0018cbc9067000c92a456f800615ba418c003247d20b6001897e903b000c5454811800643823fec00321c51fde00190d68057000c01544eb800613aa3f5c1c7106a07ec498459f807a0b9e2ce8b5c851b00a416f81c9038e20dc42488010f92236443188bb02c202c417388a7051a1b9a09bc59f026d1fa60e481c7058e3082179c2f3061600ec8c54439910221dc21c886e84df)) (q (ReplayFast.packedGroup 6 0xa04931892109d21e922f1c2cb07170b343259263046e154c2aa88090a56178c2c8858901ee0e2c38789310abe21ac2ff85a5092a104c45a879317c9202616685550aa6498c11b864b101220ec0e388351019202632585550aa624c441d47d196821e944e088690a5a22ac5d48bab0461135e3fe842c846f08dc26b8771845616362c880f689af163407b8d45104e135c11b85530aaa244c2c991950462071c6b6889d2465117e22f8b9f0831163626b8921095a0a043f68dbc89d3117c03f8419082e277c4e987b889af0b2c11b41d7952a2bb40eb8b2e86d712b453188c6846f0b341b5823709ae0054874893109d213940e38391095a0aac1408809106a09e42c685b30c0622cc20c87711122325c3e8844110ad22ce24c845d082d2246240848514790dae1b58591046d138656c8cee86d7192c14785e6846f03dc45b88c91a4e08dc1b584e0907322cc8508838846f03dc4648931116e349c2c4823686d745e403d42378bc614ac464864b055621a411b814b00f606742d24237846e0dac44889ca86d70e4c64b897d09020daa45bc64b116d232632588ef0ad203e42a6859521ba064429585e30ac203dc91089310bfe0d4a463c97d0882014a3f8c1e322e11dce07880ef034918063f8855e88ab08147d38e6d040e3e5a102c4550c02084c1088e8083ff1dcc10281fe917f23b481648b79a56165245ac04312be04ca2dfc1590b7d0c964d68937249a0cba121c24311750aee19289bd0576275a459d0a721423c8244dcab3155a12145074811832a026440842478176091a26fc4df11363b52457c3551e6122b655082b3167122ae1958c569153262454d82af1511216642c8a9a914f2b0c4c6843b15990d5e1b2835706c23c7208ac1190229117e20c841708be125229fc53f248120ce9098832914b2e045e888a38e02473a450c3b31101227e1b383631c492256551889515f522762188ba909d5174e2e9851a9137137c48b4899931e424c1b18f16912f2aec4c3843d15691d9677d835d209103f657d8aa301fa2cea0ffcfaf1fe607fc81946fb80661d92086c10d022e105a1d6c30b06c60eb21b7ce8d06de3a2a2a3c6431aed0c9615f82b9171d024e2a3809306de1bec192489583ae2cea448c43b178d223e00185ea911b24444e1488b8b9a0b1c2f74885955a261421d8aa8910722ec5d589fe91032d0493c8bab117521de5e58bd1147a12145e59193170121ce43989d7134e0ac44de414f8b96053a2f4c16d0bd121ce65582af057a2d1a438c71506c60d5477e486793962f2c2228bce90cb2ddc5848bfb0e222f723c6d2a90e5a1e344df472d8e5a3452431c15702b6394a430c14b033643d242fc5d105492176687822c90b7249c4a386cf120d211e423822c90b3260c21d8a9890ab18445a0484b952217ec566484987f63e42423c50f0c6521162d284168d7f175c35f48438a1a2ea2420c62d033a10ba41fc12f005520f64c28aad08822a9a41dc86f0bcd20e61aa8f2e90672ed49368b648b9317240fc482fa21a04221f0c5a507c1209e0c881a101e51f9630c87e4903717442af47fb9a560b8c12590f900ca1fea3d9c0190f65203e327927890170a9c13d82a8900f08548f043d787ae00aa402c23f00520b8c2af824f0ba2145c0fb48039db61bdc78f4801855e2a323ffc0ed0f491fee2df81f68ff33f2c7e3836f1f9105960b289408feb22fc15789028fe724b446482af12151ece00787b28fe312a42e984ea81cb060c07247bf96661efc5dc47ef88862e3a3f6c419082e12541e78b4080f3036403c47eb8bfe46723f4c11707c11cb639682b716611f3e5d389f3055e2d621fdc3ff08020fec85945d5804a0cca2e8c5d50ba213aa2a8c5510abd015e2ce80568f93043414147c589c22e2a08ac11503491efe15b89c28f731fdc4198098853f07540ac85a7053e1a1c27547b7887a2e3a3d9c01b10e11ebe1578b808f57010427c82151cb91e9e11291aa8f432cd44a3479f858a35b23cccaed132a0af4584479786aa07c2208c5bf03f10446088802a82e3104493440a982e202a4352450b813200aa054c0370d0219c40544115822a053a02fc50b00be020a2d7c2590b5d142e17882a70a1614da3cac4f718c91e1e49f8257170d05ee06f803902f61e1a3c5c7fd08551e1e01c89328eef097c12a8af88ee73f2c81981fd1ff5081610282111f351d56478892704a223923a2c03905cd1cfe2ff846c8e7313ec94944b9897612e40c692648e5b0abc15e8b528e2b3be481f835920791c3e27f8b228dd3031c05e83be869f16441a746d9859617b2366cfb720ca086c75046bf858a2192298c53102b605547a245319cda055c7274025804a14c235bc02511051a1e0128a7888cb00942324683804a2eda32bc0250d9910c601284308b4b00942d24633804a2eb2317c02518ed187e01289f48bcb00943bb45a7804a169a08bc025022d16fe01291628b6700942f24561804a441a086c0250219157e0128632834b00940d2453f85561dcc61988608a4306b4439916e89cf00942d28d3885a321bc2f5416d94ca0b42095c10302da04aa210d1f522110b3e0308229234d00961678421004910ce40d843308822742270cb87087626f2255cbe517c210ec4e744a781b61bc2252c033040216ca1dec41d077a4a7c94244798a1e14e223ac4751429) (ReplayFast.packedGroup 6 0x1426044922101f21b0c95888fd0a461cbc2848d2a8a47488407c86c3256202247338063010e010c36180ed0a4523f6044922101f21b0c9588e67059a49e4044917901f21b0c1668817123e202e405919b126d206e170881a91ef0ae415689ae8ecb21d44e385e111de086427981cd0d3e1d6429285030eca40ea477cecf1f520d747d6446d86ba3cda1ebc16708da02641eb48eb8e9a157a3a2c8a11df23ea43a2901e886334ac66f916504950946128843104be2812474c8091dde0d7480448e393be0e3a44bc5db11611f463e887e6905b173441648838082225a29cc4d909a214e2403c039007a3b1a3cdc503100d0afe15f8d69061e3edc6968fa48b3f3d947d7905d204610042cf437386e62962128c2511471114e06089ef24f110863cd8bca87bf14246c240f98842022440280f909f6220a07cc80501f20224210845307bd233e4678aa091c32e0412f8bcc919f096453f445381f20b1c2108089100a114a464ca77152e2ae44c3871f150d108621080f9100a231e2f686dd89f6337c29c44218dba47c404480cf01f2176413d8281117a108415f46dd87ce03e404480cf0bb209ec140842112420afa210cd691d9e3edc7cf8f430076108495b41138dba044a1efcd8523360f7a45fc99907fa0fe482147278e4e4a2245bc969206e176c81c48b59f6e23b482340379df200dc7af48b380b20c8244bc03b1d9d220e1ef871594be155a229c14508a50aee15d890888a734841ef4251940a09445124431940a095450e433789161a42126d1430b7d082621888ed207640f47f8903f0126403207cc8050a7a248407c410f8076114a07cc08901f2043c0a289971545051693a806124e60304126410f81f223dc38a810f04120512087c06111ee022407c88050e2a0ed41ef89ff14be046c4af80870aae010c269810e828b255444b40f9900a14f407c82cd100a09ec1408307011224840a289ff12be043a0a2ce6700c6220c19b810f22ea14540a2880a8baf23144a7843d1295043e08783e58832105c24783e486e730e45cc81bb185503e6140827b059a0a1408d89ff0bae05341da8aeb0c220dcc45e80f88eab169c3aa48ab91560d7477048a18d3222847d648b1a08e41541ae8f049157428c34c8fe491431a641ae8ece9137226c4508fd906be3b52450c35b06ba3b7a44dced91faa0d9c7f1488b9f923b4c1ae8fc490eb40c477b835d205905ee1ac817a8e3f06cc38f412d842604b2167c391059d21c62a584d4825700dc095485f89a221d22b2c56511c11b162eb86c48adf21242b7481d903a2126873801c9073116c20584d106a6008426983e28b7f07542df415d83620572076c54d01d91c7e2ae871e8cc70b74331412d806604b2418c0bd1b3510fe12b843e905b44ec4184809a0023ffc1ac8ee8900b02f404442f78a0a0bda3aac555017a0074434882d0a35148e24c8523080a178e1b585e314c11c5645f8fa68d8721c438a904f06ba3bfa2d5c0430505148e2918f69208627e47d94439a21a07bc2d643b387ee0eca1fdc3fb13d110c67d58fad1f2a3ebc0498f9e87670ff442442bfa08e407c7d4859f1ebd064e3aa825304ba2bb207ec25d170102f6931819301fa02f4325888a832716448bc80bd01fa064c154c2c701fd0a8615f880884ef217c0e382a0817b064c07e88a1017a465413b819301fa45e44a982a9126e49e21abc2cf21723cd41ae90a6859f0d5c41c427784ee03dc1d980fd0326220213bc2cf01fa0ecc13b42cf8aaa154c8bc819301fa10c416788bb055210e42e844318b1e02f42c488eb0aaa154c8bc928f01fa0b8490b85ab22e203040f7880509d616a42ff8431092a104c361488d9d4a084c7e5486d803207d213bcd2724f1064e07e827710da17b40c9486d8aaa07242a985d105c216242c785910b4e45e4434850f054d0afe44682b9057e2ee2404ca9b15960af44c447f19f961bdc83f47bf842a42520c9d19504ee03f405e819316810a66425838a84ef03f414c82970aaa07242a985d1101502f607e82c5017903e620c8052817b15542a980fd0fe20b843df807f101205042e8886d03d621a413b80bd137206348bc80f90b26162c2af874d102121b63f887bf1d6620262aa8553059e16448bc82a1054e07242e847bf8aaa154c8d180f71a8a244c2e8859310be0a9c0f5829e8ee344ec436473f88de102c39f42379812276415e8b9081fb03f411b87710b2245e42c785910f7e2d021b2c89910120d9478747d58b4a10b23dfc7a513821f541464237a32a03f411b889b0469182e30587be913703f43b88237113622ac1178d6d00fa07e428b859303aa056420888ad968248ac8a148aba2f2254c07e8771046e08bc6b6929a91371e943b8c23701fa14d42f6458d91362ab464b8a9481fb1dc407e858c8bfb1154409416d82da325a07ec0fd11560ad207ec7710b224a3c2c785fd22e208dc4559157115a0dd407e48ada4424ac2447c58f0aa6223a455c7710aa608dc2c78931111d03f607e8b8090af37fc482480da066200681683631ded1dc640082370a7e1dc440948099132420a400d19524e61dc411b899710251f9e45689c88fa320044c64771846e17b22f1c489091a316a274c1ad071718f4522423787161dc42f182371a8a0e2c9318231038e1f4211bc38b24c608dc27487e7059622c2274c5e30716))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6559894913b22f7c0388c06930714547ee497f8bb62ac23aace750d323ab23a0ce710cfe2ffc3aa8b04818f031c3a0406580ca0e324b4d0cf1799259e1c680c70935257e5e68b81147a324c57d495da4d60eea174c55d05d12546237842c86730ce41f583fd06ba42fa4a7cb8107462e324a5cfdf1dae0d747e945a98b522b4249fcbe7178a1d441d1893c884729045c28be7178a2bfc211893c8ffb02643fe45e7961230142ae85e68e8b0c2c3a2479791d20d8c3cb8eec8a2b1454771493393c2400a498d0a306b23c8a496c50506411fbe19f84f709e642d238fc9490746301a2c2c7ef137912265c88b0b180e2d2438f89d8849b09340fa4487890e122c2448abc890f286c2438a1087d30fa42c2488f890e122452645d38c36174a2c2c58521660fac861485783661d562ae88fe8bfb147c2c045e3a1623cf41ae90c080a7178c02945d38c4618a430040e78142039a28ac35d1fcd12ae01d8eda88df188c314862d0c01025e2a680968603009427542a78bfe11ba151c00503e234ca0b4c1690bda15540b482330aa60c042fe864f017a007425583af0b160ad417085d105460a9c3aa44ab8aaa05a411983010bfa193c05e801d12a60c6488d82b4856f0adc59343ada05a0cee77b836720690c062fe84ab02d208cc05e885711ca162c1d783ad0c9e00742f684531222136c19d8869097a05142e98515031a0644180842c86772a942478a0f0bee2aac050833b1e2512ae0b48233017a088c0c388e4875b05a41198857154505a611680bd003a223c15d85fd0b2212b405e857909560eb2065c169066a0064065849b21e90eb60c383ac8957061c47284ab12710eb6816903320723bdc27a83ac918f24e45c0825715f50ace5c889d9055e2d22156c2ad05720acc59342ad93620ab44d147af8f5e2cea255c4ab125a0d8c463492d9c92081c7734811833620420d2c095034911d624284748bfb17f4491c5ed017a007444745fd8bfa08b449145fd845a17f2491cb4112aa0ad233dc417084a19ea0c9c19312451f564e58b3b17021b3c5e743a7908613ac1d387d492472ec447248f78422087473a48c79d4a081c7fd44aba05a3a8c1038ff886372a8c5568a9511ca0c6c5594433886612aa3f3c4fd0e45019e03381688847191c3a14301879e108c46342c385860c040e747d18fce23dc3e8491ba296261248bc8e5152a2a943898aae92270f948c884e692232a9c4c284431561242e55991b115550a9e5d582a691df02f463f4899817a0ee2431cb2b040911f673486991d2d11567d78e9b042e40ca102c47d08aa08146fc4187a29a061c81942a792aa0cbc4d68515054d20fe06d88e48cf7105c20c84230c2116f6431914a8b6f0ff41ff8f7a80e301c40d8867a898b16f426285b6885704c441f4069a202436c214842b0a2e01a21fdc4fd14450d961b2889920fd0ece1d983fa8fff2f3c4e5843d178d0d5e5238bf70376300a167c2cf06ae23bc3ff490991fa3f6a483cb95137e10f45cd42f78bb60bda482cc11181a10f44ed49038aba156c51048af86c622ba47ed0b52146406418b8f8291df0d9c48d40ab8f4a02ac5a045b182ce11ba2cfd05b1246167a1adc6f71f4d05fe32685b0828b42440bf814506b63c4a475c44f042a4aea463c4050699228645885db138d0d4e2028352899b3eac7d884cd1f4922764f18c23087a30da44bc30707c915464ee84188a9f33447da44058a9e15421f9c3f30809202e8f788ea87e7116c1f94037806e00fc01d8ec2900f42f41ae8f388fff3c7c1af909e8f7f087c1088fe88ecb13cc953474586ba42da236d0a908da42ea2c3d03f1f5e41744fc8f6488631efc7e543df85c2173434342bf91960afa1a7c5871139021e4908086828b42447874087810e20144108089028a0d3c1ef919a828b20140438821011234840448805010e0ed44af8c0b008605143a2830713fe10c23a2c089010e0ed493c81448a4701044034509890629321a7c805010e2084402834f058e022452f80c10aae135426791651a56093a1a7d22101120d3c2a692b11cce148a229caa9156210f44c2434f900a021c41080891a420d3c4028087076a2f641db82cd13fe257c60b830708630f943d6434f8112201404383b5059a114c41040f98c26473a043c805069e231c044834f100a14241c8922101f2021c3a292b1076214f421847458a7a1d92043c8050a7a0d3c284922101f2018c5eb808710ea271c477804304320c7c2f08157131510c645b82bb18022e3c8168ef706ce19fa1a7c745058e14241a782810ffe488407684308fff15343754431917a14241c8880508621d465f389cf15fe2cfc38f8b848e8b48841a780890a124ac41d8854d0a470a043ff434f81f20d3c2ec88b104f60a0445e8744869f03e41a780890a1203c407788050a4614f44e382ab0722156444b85e7980a275c3a88b8e8a4714f44e38343071e0edc25b82cd05c227fc3d683e7091e2284273903b208210745f88bf30a3e2aa21a7c063010e010c284922101f220141a78bd70686148c4ad880b0c9a179a405ccdf190e126491484948a47142407c8343100a022416682e1102e148c73384b7221e1a1c2ab4523902e0b84031837f0112201432886870aae133c643814d10151426910808901f21b0c958850911fa148c1ef872e91fb03e428482bb1019) (q (ReplayFast.packedGroup 6 0x82641b81f8818734a400dc01b0186076611580868187006c0618086839b004c72a40ed8fde0cfc7ee84ef1fb5030e14080ed0c520b1400d862b044a07ec06182ab241e13b40ec81cd003e491410482bf22f2399c94d42bf9a1e126c1f98551127d073669082f704120734125c9391702098c5e641cd847e07320ecc2f919be1524312839119fe076400f92450706092c03f807d07620f5c24a831e84970e4418541d99a4235c2076c01b01da089447a82810c5607ec06182ab03b21cbc13d82bf04960f9c20c8471061a123c2fb8209007e23f43c58b8e861b0aac0da83931b9a1d0215fd219057d092e8bc87a5230e186c21787ac83b3006c11280ed11ea0a04162862b01860aac07783910912257c0ec8751083211c412583b1091e17dc432837311421e2c49992c70619092e47183b683b322f4447858503b21c043c085fb0dc218245bb40ed8502006c315822501860aac1da8d0f049625ac21180ed04110ed61c888590617343c21180ed1155073626f8523039a1a7435286a90dea0ed41858809083e24c2185c3b506aa1e5c18581d31e490ed647481d31e4e1d1484e437f92da275c5bd88d907162ef45d18a3b23622eca190c0391165031e063838c83e7016419041d983e61612061c0c30a22006c1bf892f0aea1e9c0ec891f0c3a461c69583b50d86219a1bfc0c30a22006c49785750f4e018c0418043123e076469583b50d8626b45e742f7a1be19ca0ecc06306fd030e17b801b010e0b2c0ec806319be0ccc19a80c3050227bc33d87a485ef006c0ec8087044a23d41c8801b010e0b2c03182ab19be0ccc1d8837905ee225c2f342f7810e0b2c6e641d98036021c165801b010e08940fd88c900c60b14687808300860c6c41e83e701da25ac3618449135a0bdc5a38b0903b2153a41ec96b117a24fa17bd045208e3ea417b8f5e857f22f401b88b5107a0afc2ed89a491fb0dcc26f8809061a1fbc0e682410d3a242435685db03864292464c01b0c56006c043822510b2006c03180830086343c1558bd7072222ae4b589ad0bcd18ae1658086872718ac1c990c917b5225e4508866876b0ed44979201003d0c86120832088bf117c5cb485b8182460c4184857863635b241ecf431ad23d7a411c22708f11cd631b873c864b22ec19244cf8f3e08c218dd1830635032658780c9019a0cc218dc31b1756133c71042098d86082200dc7350035200e7db8ff704023a823ffc3fd07fe1d567c4835d1d951d260c784bc8e6b135436e82cb03451cce0ca89c0840f081c0fe8e748e63068c26a46f3800a1bdc65f4515800a09e437b8d328a1725a486583a3073e250a25cc31b126d11267ca86991fe10fb682c8f3501b23ada18fc34312bd0a2e19c88b107da410205fcb9113b2268c604401b85160aac00d87fb01ee0e4418f80bf10ad0c7e11882c5119100fe01f8b9083e71c041c5803f980e0964585401b8516006c41a8231055620f4124824b0e62066c3148822803700fc66f830705160a0418f893703e607d421189ff00360f9218fc261117a0aac8c1873117560eec57082cd13fe1ffc18f86c2888f088410a8e6e86e71a6428a85db115500fe1b981fb19be0a2c162828104f607e400c801b12d612b4211889701da106c01f437383aa078c1b9918307760b2c1408587117a487c379831f13590dce0f281e303aa0dca167c2cf17890f6e42d88c286e70a2c8c182810092390c1dd8cdf066608fc0fd82f9095a0aac16583db07ce105c20c83c3091e17dc1b984df0fde073c37b88fd09721a9420d87330892111c2ed8f8486e724e41b98263170112e672187ef039e1bdc47e86a50cd212e42bd921f1bde275225cc7551efa200c0aa807887b7460c1dd86f30f261eb425c849708b6059c1ed87490a150c7e2a885f6807f22f44658e43135a0afc223831f0e6a00fc35381cd1f5126b645088b50bb63dac4d2cfb513f241124d1c6cf16be098c48a496d98da2f04131896c90af20d442b4997906a20f23c5c70107162de42fc8259160503ce3c587ac817f06f407980bf132d23260de81d502b223224ccc5db22d1263e326883a9193342c48b47fb837a23ea398c64d058e2b5c3fd46f3970a273c5f486cf167d0c3680d85db203100fe01f830c8893112422381550bb63ac2186c6f7061a1bcc3988449088e055473e4859a40223d41dd483d955e2a8c42b83a311c9098641e8261128a097c49348579042261454a8aaf10ae29d242acb8517ce098c49e442392d6108a40acfa9208a086c74b44218c5610841cf88148f3f1e7c49b483d91ca2a541318aae903b04248808d6c88bf2c3412c8c30880f4a9463443bf83e240ea130c26104ba2e3218dd183175620745718248853b3b3c37b8ef88537028460942998532463c82c4299880e3be41b08efe85170a641458cdf059634ac14d82cb058e1db48cd83be853720d441e42998f4a0a2e14582cb05021fb2145c2ab05020a6c41a829d13320b1c20c81b515ae11c418d80f7072223244ef845f10b2229c14582988637138c18d429d906a0b3413d88bb10310a6e14d82c71a560efc8cd898e85370a0420c82cd05360a7442a49999a56092a4cbccdf03e90efe4c79183077d263e66f81f2922f337c31943bf922e0efc866898b9d0e3ebc82d821b1d35153e44186f70a9d261e7d9906104363a72211c8bd0845) (ReplayFast.packedGroup 6 0x154c092814304490a6e1718192844b1884170801d10760b320a1c01b075e04940ac81d503f608c468792b1050232e400281431a0a36d44fc8d3282870b8c0a188c70ffe0d744fd8d46828705646c68d1d1c7e356458c8e18824b17940a189210c5604940cac2810b5104960a18921003618ac1d785550aa6162c2c98579055600741dc81fb044a073468792b105020f94300830d0be60a6c185806319ba020c2809143005a065422e83b3178a03b40928c9b1135065600e89510f260654234847117d62e142748a40861710a4185868287cb07343d683db908a0f921dcc08702850dfe3c38b0086b310a45a04317932a35ac461416394662e245c1816317210afe4a088db1186249c1ac8948849b40a4749821b1f49070e16e82d9165d051e592847c82870a0400e80710b26162c2a9855510760934162823110ae050c02481c30f5a0c341a78429067e051c23241c3908a0a6c217414390ae164c00e85550aa620ec87e91a5001e050c1dc9183082207e431188ac828743f42c98391075e004495891a5001e0c0c0ea885703f600742aa8553107615e40a181e7230a21a40cb818f09b60dbc25e84710a9e05943d887d501421c340bb414383aa10440fc86230a02450c2c1848f0a9e050c46383db014219cc0e141439c86050c50183f30a91093614080710b2600742aa85531076162c166867b097227fc15f824d16810afe2aa84b913fe154c00e881b10761eb414dc41906fe105a126c3af0b26162c87e8555097227fc00e85531076114c00892b1234a003c2aa84b913fe154c00e881b1076093411f81ef0bfe0a6c0b2825d137a1edc5c3416592762464493894902ca24e214dc6cd094e266418b424d849a123c0c9854f0d9a0afc50185db13ae251c14d8bce8cf701c42aa8553003a164c41d82cd04f622ec41a845283872ff40e185db1e7919ce2468c0913b22e443678b488cd73b3c723821b1e0518268a9847c8bcf066c94d44bb891e043425d4325926e0c9218bd06520a63dac7da83172025154616585510bc702f439845a98fda1e922cfc4ff003516165258b8f17f619ac6044577971a29245fc866b180d154605e801b0aee13fc68582310aa20e4c3cf8385031e0e3c418457789fe15d605e87148aa30b1448b454f9496290c21e89748a933d0c7348fb711ba3eaa291c0bd0841101e2038bba8a3f02f400d41df848201640ef41439d3a41848318f6911a2412a09ec13d13a2050c4d34207840e3a0a28dc0250669111e2238814824b178c6e281248a2302f41db44d7908e08d20e3c1c700da00aa266c577236912d655684b5180112ee4898416896b147c5ff44a79d1239a446f8ea089132a945578a0f12162a8a23dc47b090a2b12223c4471d5d0f4e01083d309ad121e0f1920086c3227c677836119c911be237904286a32cf42a68d0306a111be37b8fb286031a1c180446d831a0e9a22bc71712e5115664b892a883f107c236443191f22492133c45511ee223210cc2190f7e10c210cd05b1f5e086481940e581ca099a1f6ca6907da30ea224c33f00f510e62df81f8853f07540ac85930b160a7c32b40e3836e494c07142bfa0c641842ed82be885f16fc43443ed94d229b42418c6a8617157c28d85fe81bf0fb406f830a853f07ac14f4423904a20a220fc8af12610fce0e884f322150fbe40882f0876b056c25a413587de04d21acc47b06b10e4e05e920e87070b1c416437f8a9616a20e4c84910bd04460e4811086e701fc3dc436f8bfe1cfa14fc1c9053d058e0d5816286b306cc22b43578872255219fc19503361ff206fc0e101be39320d2cf0f0dee3b4a04bc097034a126a199c1e312a90cb64c183390ded0c3630d846e80a7121c02942f78ba21b1a0e1cf291e7a3b7c1968e4c83773e241ac8eca82db1044118407180e20b2c36e80710c560b1c165801d003613fc1558cdf02da1db44cb416d8aae337c183885f16b615ba061ce531d863dac7b084a71e8502fe1e181ba80e31cc4061801b09fe0aac05f8087059a337c874800f04f6070c1998261077627fc2cf816d121a487c038890f091a17ec274894f124d070e874800f230607d44cb416d8bae227448387131209024e80a8ff7209a41540498f04817f02fc0b6801a81270d6404940bf817e0b1400d84ff21d2003c69b40bf803602fc0f1816c817f006c05f816d924208c205fc0bf03ce089400d84ff047e07ec17b80c3003a0aac8c1827b060e155c9078b3d0ade15042a58197031e1cfc1dd831b02da390c1f384bb08160c340e18e891eaa404c80a88d1201d0c3635886ad0e521a740e584cc82db31fc0b641c38472070c0478efc817f079c11281fb061a075417b80c3003a006c27f82ab060e155c1c2856f0a82152c0cb818f03361cfc874918307760c6c72184bf097618d430d8471081610b419f83570d5e1ab43ac869d03960dcc12580bf07b60dbc0aa8b7286df25d44ea844d13790cfe72183bb049602fc1bf833f070610f40aa8bd506de3a3a1c1c97521b226ca19fc33f1e810dce7a78f4d1e92176c27791b686af08fc11c81c3011e3cc47998ec9225a392a19fcf571eb63d6418fc5db0f350c360f3801b09fe0bdc061801d0556142c1838557070a15bc2a581970e7e05b624a84151ce20f0c0b6835686173a7406d8f0085ef469400d42bfa0c23a747d9832d2095))) (q (q (ReplayFast.packedGroup 6 0x16442c78191097e06740d0862d05c6162463f838d019200140eb80fb085a27041ec849106c2231c15141d7800a056417181d7118e0d8c3798cbf07ce0ff41828c55094a32ca0ebc00502b232346998515009a13e40bac3e718aa089209cc50d00ce21841d340698a1a13ec29d85910b1e162405e801d10d2154c0348937019205a41558175065e032c2ff81390c5e075a0bac2ab09f614ec539817503af06440ac827903ae064c25f889511ca2ab41cd851482eb13ec00e85b30b4a17fc1e8849507d2104c5f28beb127a2f1424080de8193143427d90e9234a003c96083351382066c0ce86b721e901a61718175019216940344205853a143c1024395842644621b9c15b18f50d0e29e8a8302d10cfe27b8033042e073a19cc76509650cb60709118864308d419082650af201c2190c23f0f3d0c76279821b10a64a7217cc0bd11cd0bc6300851a85cf17ec58a42b5845e021a14ec1fb010e14fa103c9590bc2359a0f9c08708e608ba0efc0bd028506660fd82612402066463f816a833302f432784bf1412064a0bad201165905ae1039128829f18bc0a7416791320eda0afc55b072a23fa08cc64f0d8243742b2846d0b29045604380f68217248400d40bb85c20ad205ac03b063a4772046cc4118b100d6043807f0bc614cc874803480af0964085918d233100d604689cb006a02343d780b4806b00d404385e30a66015c114822b12aa03ec05e83b707260452046c0870bc614cc05e9293010e08a405e8057006a0edc90080f101de0e442f185330bb201f403f822b03f61474067819905f2483c26a830707de02e407d895b067e1a1c21687730c6a045c0af811902ce05ac0da80bb0bd20f8c04682830686226c1f3811f02ea1cec0528f0b1e42234c79f417594ce05d43478785080e0ce44194199817a015c01a83b70c6202e407d8005033203bc04385e300fa01fc17c83731402189c1eb84990bd2138205dcc1b092a059c8dd40b583be02d405d80870bc614cc02b807f045602f4907929305f202e40a280fb067e18420efc0bb010e178c29980bd0c52256c08ad293017102d601a80b501ba178c07d80bb010e08a4900822b0722015c03e807f03f602f4067928303be117c17c833f0ee6059c24a85e908aa04520efcfa71dee402c465817c816b021c114822b03f6033c05a40bb806a015c28840b5817602d40f89016816b02d426184f91e1e3fe483d902d011e077a05dcfa71da63e5c7e28fa1048219b205ac17d1dee3c3c7738f110082141c0f9407b89ee13e48434035810e015c114822b03f602f414e8d27006a02d403d8421212e40cc8448ffb1f963c5427b82590a0e0c8203dc0570bc60a74693917900f61f1205ac0bd016a27542f1829d1a4e45e405e843b00f62fc205ac057017a2ffa01ac087045608a402b85e3053a45e4178851d017a348405a8035016a0b9c1968b3315e6270c5d085630176128c5b38bbb036a28dc0b086390d961da42be432d816a0b9c1dc899b192606d419643b9855e06cc5ab8ad50ab616ba196c9030b5e25ba05ac2e7017a06d41598e0d065a2e0c519848501690cb619682af132a324c4ba432d95a6324c51542e7817a1aac5c982af0e8e02f435582af16850a7604385e304561f4c04385e3053a009c39780fb05ce0f744fe42e7874a153421a429d810e178c29982e70fee1f7414e42e789ca0a7605e8556851740b460e8fa6822b3f3460e908280af02f4398808707720ec41148d210a6602f403f8d2725260be422480570722257a02bc08704564a0c04383b90c9a14cc05e83b112ba155c1ef854b0a82483c18382f9252608a42ec8d27251e03bc11581bd00fa01fc0fd851d022a0cb4273805711620a2c1f2888305ce0d7414e42e79f5a0b9c81043e59f523be42d19040865b123c3f485b080af03bc0de808700fa02f432683b112ba0c1c08a82f91a4217641c8807f03f6139c02b87c908e206f40fd80bd019e1fdc1b9808d02be125c25d811f065a0f941f98b89170646c422c8af487e72e945b68af90e222ed21f2c0bd067200fa196c32d1296029478d432d865a029477981df1dd1029601c866f01490ce631e81ad02ea18ec34686131a222de2196cfa31f32077e28381de80af015c3e4802a80af0ce404683e50dee0cb427a805706ba00ec67c8fbe80af3b74768841d00ad0f964a58c250d3a1ab41f2835d1dd6279477a43e5a03a279480343b994fa178a104c209142e2b3456083cf08f50826104848508ee2b0c1e78ac68413284c50d83cf08e9008e27d80230a9a143c27580950042006400885910b12163c8c282090b4a206c40e80c70e99062e24783cf0b0612f4311818a873b0e241c6819b012d0c2e29a87ac844b00cc92d40659ada01940fc4195979a24e41ce8bc282df15a42f3838c82bb006c0ae82310286254c3f2855505960b140b782cb032905be0ea864f02de157c20885bf003e15a400c880b0d861f520aec01b044a343c0a189530fca154c2aa82cb058a0aac0ae87a510ce1b0c14c849b08b60a0420b415d8386343c037801d0c9e157c25f8569153e069c0c692b1069e1b0c09e854f17a22f0c49c89cb170205743c042258036050c16589570b2a193c0ca4143824a16440384125824a05640ea8143124208c466d41438286006c2aa8553024a188400e8281107616a20a1c01b0aaa) (ReplayFast.packedGroup 6 0x4e40a3c0031f2504e608c8e631eda036417c80bd0a3a20fc09c8f8a827b04647318f6d017a15e40018f931e9e0c7494e8f870d421af406c8320823304f408c89211f09046608c81f11e9d046606b8f9302323d3a09ec9211f0a0c0c0a38f8700c62a7c76580bd003a0d8c7c585930279051e7a78f8501ae3e4c2bc87ab1ed904f6691836706ba3e447c48e050a9a0de43dd82f082733db47c982150af20c7494e804d1f0e1a8435e81390f1e3e24765835f01b23e441328b37047e207209ccf850e321d5208dce6301ae3e4a08cc2151ed9035e7a780d7010d03ee001882a81af3b2c114928f1f0a3db47a986950d4a19c406b8f8b0eb63d6a06bc0d7251e3e1206bc0cb03f608a47a78f6d1ea61a5434e86a901ae3e1c02c85070efe3d6a06bc0cb1e9e3db41148f530d2a1a7437c859101ba349c7c4836d1d9602441ae83410a821352065c035011101e6019820f03a21a7c3ac84f30a0a1bdc19e8443094901367a9807909e6013203cc0331f163d4c107850506723db202ac0cb0b223dec0ad8f7b09f6015423c898504163d4a02ac9d503f63d3c7b68ecb1eb601e463e808f0cca130c356823904b226f2026c0330402073c34f87590d4a19a4026888709623dec0658f9300aa24b412d8f6c8197348c2f240c987ce4692063c54d08b6307c149802107c61a0c269859325250316062848d0902291a062c5091805025604a80b5817a000c092815d0c4202d204ac2c5000613fc874927d001e025430e86250c6215ac0b6409589fe49f459b82cb058a02f40018125018a0b8c04a823112a62d0442b8428818b13fc93e8b37017a000c09282cb0b2a254c267864f06b102d63188594812f23cc957894c812b254c32787e50ad6157a049c64f22fd01a62a8823480cf18a4311861b001e004c0a740658b36067a011c023000602f400e85550aa6263a011c64f097e06440c680bd003a008c2aa855312a20c341a78065092e2704301830080cb0f6422e830080471eb424784710006193c8bf85530aaa1eb41f384bf031a069c05e801d004616542b482f700d1008e05e917f032602242aa801d0b2a0c642b38569126a01a432e81f5001e43a43618146800702f42c4858f0b22000c29a852d0126008c1138065218a019c6ef84bf08e2069c3d6848f012a032c5f18069838604f42a781650f62025c18b88c706fe01a421e8864812f025c5e88bc9079a2e0204bc0a102c6151c2c240698062231c06b868902ed019e00180650a6a2d02032c0030a5a03242c78589017a007403380bd003a000c296886900ca162405e801d000614b406485910b1e13ec25485cf0bfe052c08c849480cb162405e801d000614b4064858f00ca019e2d2886880cb13ec04b80030a6a16446ef87a48047000c29680c90b22163c2c484fb017a00742a9828d0b4a169c032809700ce174c3f5806902720d4c011885c812f112c20940678616000a032c09700ce000c049852d019216442c78589017a0194958835110b9019605e801d051a169c2968065045a03ec0e685ab018d0196084921d00c9025e2a9806708c616242c780c90b22000c05e801d051a169c2d280930a5a13ec2e983a70fd60d4c0a5818d0046343c90084d680cf03242c4858f0b22000c05e801d051a16942a984fb012e13ec2c88003019216242c780bd003a0a342d38067062a0a0a033c591000614b42c48067012614d40fd80b510e60dd205ac78d17c602f41b885d7120a27b40f887f8812f174c09c8428812b032c4b385f68127024c001852d0a6a03242c8858f0b1213ec05e801d0aa60a342e8881b0b4a169c15281490bfe44040c69287073a12fc4404093858a000a034c5d30851000e001808700d1000e06280c90aa6000c04981750aa603242c8858f0b1213ec05e801d016a0e341c4818f0336025404b83a708c217fc14c852b023502d62f98c7f1dfe3ebc81f901109f2023c0cc8bd117962c5405a41998d861eec14c4175818a03242a980030be6024c2c8858f0b12377c25f8471031e0e343dd86c3114903162c8858f017a064c06284bf031e4612062c591017a064c90e85530b12031440280c90006024c2c784fb003a05d4295886b0bfe169424a83e908260b3a0bac0bd03262a0c0cc8812812713ec2c881751bbe02f494780690b12163c25f818f071a469424785f72302390c1f38b3708e203242a9819d049e000c2f986030b2e169c36b85d9034205ac0c9809316ba3eac7ca8fb1077a3e920d0c193152a228c55940038b1e13ec05e801d0ac2187c001853a833b13ec874800f0b1e02f400e8a8316560b1c168417589f643a400780bd251e01a48d280c90b22163c2c4801d0aa605d44ff834f0ba648ac595818d08520e742d28c7f10d605ac40941758aa613ec8748011001e02f49478069234a0c5406485910b1e162400e8885168221ac16885a50b6610542308be318fe05ac1638b2a819302f40ba85910b1e064425f81a105c61624064838d18fe064c6d140c9819205d407d8068819302f40ba85910b1e064425f819d0c5a162400e8841108610b443489c107b20324248829b1b4636ac45f84af17c905d6296853503f616442c78191097e05642c480bd003a21a40eb82a3193e013418280051a9613e40ba86f6860b067431680c925350a8e1158dcf05c221ca0ebc0bd003a14b4434853503f6)) (q (ReplayFast.packedGroup 6 0x77607e809d05560ccc39641d7813e022c07e809d135204a60f18d20813f022c14280bd03ad022e12580fd03c2193c04e809f08e215ac04580fd0aaa07f404e8003045e08d40f281cd241a0a7c141408b824a089c3a4808a813f04a404f413f858a0cca094c09d01fa078c862409f841607f40f083af00a207743c6820d12ee23144df87d90fb626a44da89db05b2190c6b78161094602cc29086e70dc20624331868f0ede04fc333809b013e194c33e89b513ce1814094420d970207743c6820b03fa07841d7805105b235bc373893916762dbc51e8bc30276058425180b30311082e0ee8bce83fb02742b581750c9e078643381dd81fa02741658849051e124a0edc0fd013a0b248fb41d781fa092c04e80c1049207543ea919b1ac215d20e3c8791da5061e1dd81868377000c11a41ab800645fa0cfc485192d03f6551819f01f9069e2e5868a833f2a8c05e88e0832f02f42aa85530c96000c00e883a81fb03f449c415983f6021c41a413d832e0df4153412b821228040e3411d842607c208cc03501ed02ee2fd863d012e0aac1c54097a4da1a443be811f0daa27c2032c84f1b09016e2798c6e80a304f446c8456800b0b8c04e8db51a66016c68284f700a2364c1708401012e36c400287950d4a1a8c03286810ebe369c08e8d91020a49ec3c885d9191a08ac1664005800a4a3c13c40979a66016c68284f7007a056410181d10d4601943af8da71b8204746c8405b9b6a34cc0d58db1199601446c9827d1b2200142ce85db07320fe41898daa80a30aac0288db1012e02ec002815903aa016a04bc2ab2505016e947822c80a31474155928b02b2147415581d5045e02ea002c15900a2025c0958d93041a0464002803b00a2056404b812b1b26083469981d10d3e1d6402d412b8a3e014428e86310c42049400d409785c60272028c051034e067c171812b0006025a0cfc1bb00a2067c65c812b000a18b40eb84270b22337c1e09257163d075e2a681c389f6000c2ab41a7837601440d38cb9000a0d8c6d185910385069e0dd8d05000a34cc0d38d68838700141ae87391b3906ee02881ab8c4218b4140800309f6337c2f58536825700d4413405180a205640ea8281045e374c94580ba80a305640028db11ab21a54351875f0d4a1a0434e86a90d5a07f41938d1d19ea31d471f8409025636340478241068e08e400380510002131c26585430a8a0fd40d481dd07321cd42dd411982b214140028ceb197e01040e8869d19f6333c35482870231069e1ff8004834323941cb8aa4833f000c00d41199aea001c0f040c981923dac0018f431242394c019804d228a2cdc39883e71ece17643bd40c9809a176c49080c91e86394c94e869f0eb2046426486a30ebe13cc2dc4075907201d20cec2172519066632f86a30ee9064e03287748323000437d41778df6001c0b840658d461d7c352803d0b36076c032416d89e2264a0b1c01307a505462aa859e80bf00d402f413790820d3a04ec03f172200fc51992b5007e2e0401f8a3302c602f401f8b8d0c7226f40d48aed0aba0b7c4268b610cb617ec0b0869123f61e143be876f024602743a586d5070e49448f58e671706128c62e81370ea500fe0b180bd02ee06cc0b69227242a0af401f8191244a1e0437386e10ede48642468e6703262c1c5ba8bdb02c214840a88c5c8327096432d8ade8323058c05e817702da485422291ea82db058c05e803f02da47ac90c84810c7a05dc41082cb03222dd452485fb02c2064c706869304d20a0c07f811f22f20e4439d4193890213a20c8c39f04b2287c1738ade82db06440b180bd02da00d4410852f045a07540ac8035037a342c62286328323058c05e82cb104105b60b180bd10420b2c0b64177932a09644ea416d82c602f4410823500fa08bc32685ef02fe17220b1c16d02c605dc12b8b0a82ef058c4a44175800616520b6c16317210496092859482c7231c0b1892714662d8424680a1035605d48a7863723f5058e0c9896b003a05b40b189190bf6236c463848d229e0c5c15e84e882c7095c0ba8b0b02c62b7a0bac19312d600740b6c28f0a6a0b2c05b4163862e231c8a782bd036e095c6b786e70d1e06bc50f414f85ba18dc2e18616828f18fc31c8c08827b06a40d581ad1181046e2b883a48233086c279852481af035c32092ac81af30043248b8e810b0214323863d187102165cc8639173901560428232809b01347c28f4f008213e408d81cf0d4a1bd46e583e703e201547c58d230f260ecc06387fe80ab01547c98119009a006c7bd8f851e9e010427c8f6d0236073c34f87590af6178426040558232013400d8f7b1f0a3d3c27c8f6d0236035c73180551f1603841b9405581ae0154731411b9e9e3db410982150235036e1ea8184809b013476584fd21d2035c731811900aa3e2c06d83850dba470c0dd8938809b01344908e62814f07ec043404d9eda3b2c7c9802f01b2013409e8f890122029c33886a5253a3d3a026cf9309fe036409e8f8903760d7c7c58f91028e3e1c8d28b371e9e0f9c7c7844f0d2e013434e80071756042440e87210702106c2b785970795051e06c8146827b3e4c06c813d0f1e3e1c0a3c6f11e9d04f603781191f1603dc2bd89448273013c1ca41199eda04e408c8e630442051a09ccecb023204f409c8003046104f609e81399e9e) (ReplayFast.packedGroup 6 0x11ac1ec818482a70034145414f8b7e07d2002c005029d041e002873c81bb001493840d5800a035206dc005031102a60028660814b001434d409183ea05640d08aa2811f477c0b6408186d6300c523848b17c901d6417885680b3062c30d805880b70d7c00640598c3202fa01dc591017a050c117403186f2018c02d400b881e1c8a002c0590152001403a800b0a9a1e3c87e80112562126c00a91a509fe04d438e83af2525002e00280591a52002c65d8cc119c21dd434e86f90dfa3322005c00500b202a48d283e71a5213fc93e800b193a343401d8d488017001402c80a9234a43f400684ff24fa0d7c018800b1946102c653403181b200341af8d29234a0f9c040808f081634640188d54811f345c0188d5081030244251849f06121cac39286a70e121bf41a284c3010234041098c6e81031dd469740758f1213fc8d2831512420f9c3eb87c10f3a00ee06c803189ee084c0aa8176800b016400280750f121f0c27a80810ef2153401881c30f7900c603a80050f121f0c02c84f501021de401887a30152127c28e85dd001a00ec04780a50ead02061ae80810e0a317a064c4f5185a444437784c921dd029622d85ed17f5023e184859b0e42222203ac08f01b600c400280a900ea34ec4b18dd480eb023c05480db000a01d44948d5a80eb023c06e80a9001a0d741b380db0062001402c84a3093a087c2ee807514de35246aa8d430a9a0de41a685ed187e123c625408f81b603740188005015201640c0860f1bee3724277821f0bba003469f8d890072032443e808f0d3a1a8c26584c90d5a1d7c11c823b0496131412d80a5091a025a06dc6eb0152037401880590a9a041c6e48de31b121bf406d870a820f164405480050a7207ec006854d01ba0d7437b8d4881bb335c06e859102a6153429c8ce1199207ec08341538dd6037209ac30d2455041e37e870b0d4e309466040dd800a335c0188cd319ee02a410f89fb198101d639387e280630014054805902a2006c0068553006200ec2c585910b2601d466b8cf712c6330203ac0bd003a15e403a8df709de34fc01c821503a21a7434f87210eb20c246f681db09d614042284075801a0d9c71b89631aa900ee3c487b506ce1f0a018c01b0aa602a4006805900621e243e1835d00761de403a845b078e1d5a03ac0bd093e12741a691830ad205d43278965012a01d2002c05907fa1f0c002803183be006a002c0a900b20ff406e8cd707ce37243e1800d08e200c430a860f1a7e362401c821101921a7437c86fd1bc60da42a680050e0e1bac6f687831bee166c303824081bb01641fe815281b71a9c69f80c989ee084463740a980b2128c66687c71a6a02a40648dad06be0d9c6cf8d970a9a24843c784ff062a323c6cc8d070eea1a7432a92430dd636ca064c0c91b2e036c35286f507fa372a06dc0c91ae6365a054c4f7007202a46d680c91b2e35cc3e3869d0d4a1be437a8081061e367c1f383f1000a36a2064c4f709fe0c5459b80c9032636a2054c0db1b2e13fc8d2831507ce341c054877481b7100c6b440798c9a0a2203ac26f1536094c579405999fa01646af405b82ce1eec25b820a80b3363c02d8e1f00b232d43a7807509f638147208e0b198a1f8a03ac08f037e016c70f8059196a01d46fe84f90382016465a874f0e322f5c1bc8d8300324b0403c8e4080eb016c70f8059196a00bc3a784a30942127487e8d29234a1e3c0088015009a0f9c705849b25620bd4027807501ba38cc23380db0a02055437f923481bb0f24083865880eb1d3c3c78e0b1a52013402c8cb5093a01d409a8e3280b7016c6fe8d29234a01341f3826d06be38ec59b8e3307921c94384827c80b333f402c8e1f124237f402dc35d04d901666af80590e9e24846fe871901ba360c7208cfd0406016c35286f5050e372a02ccd5f1c161d3c4908dfd0946128413c8e4109f616442938d8300b2141c19487030d4e1a546db42799c1624846fe87e30caa1bb46e5828d1c3e09e467e428d924237f4143c3e70e9e0fdc1f58e33000a38ea0e0ce0b038236da13ec6fd1b1d09e627c871a84db00346db41c18082128c2508213009e073c0e0832284cb276415c8b9084af013c19641a983520a0a125c5dd257a32ba074c1b701d10926921804f0be109062ee826c818f05841694005800a031a034c00500d108ce0028550844f001428d421b800a0f6a0aec00502b9085e00284d6841f00141f0410d800a0432106c0050809082e00285d4804b001401241fd800a1ada0f0c0050d0d0776002865683b700142d241d7800a17920d4c0050b4d045e0028116827f00142d940fd800a157a05fc68b079e247204fc013026235ea045c777119d02164778420801b027c00681db167500360eb809f011602f4042809d017e04fc16d81dd0352058407e8b3116aa2d4c9118b4d001a12842e086e70dbe0624901927081fb022c04e812901f9077604280fd013a296451a8a5d145a296c52981b3090e0af46b784a10b82293c91b86de827f022c07e809d0252027c59440bf813e02fc07e809d027e2ca205fc09f011603f404e80bf025228b205fc1fd03ae077404f808b017e07820fec09f01fa027409f8b5483c3027c07e809d027e2cc205fc16101fa027471c86e70d1e18348c1919b1a4218a430e857303c62d4c5a5844516a2160c5a780bf0295)))) (q (q (q (ReplayFast.packedGroup 6 0x40e11682350a1e07e407f8b1e80f703dc6a287fb00f6040c11a81892335040e06080f702062cac0c4824e820717b4488407b81fe1ae2020c0430502040c0208261013a078c1164041801e010c14081030082049c00a80110856011c08f831b2306061c09c813f1e8e41ec03d8ea2827f0ff442a40a983f602a209ccfd11d56423403dc07b0271049e0078103002a0044028842b023e04fc09382e502d6098c3e78171055e28bc19b8b5e82e325ec19b8a0682d70b9402887f302d622e419b88d482d7014415788d7066e2452093c00f002a004421582810206049c42a89bd088210dc5c58079170d04fe5b087a904c61fd2096c2ad03262a3a093c1030502010c13080070469040e0218281008e05a40078015002210ac0818127013a07bc43489b9029a1eb2093c2811245040e02182810376011c0b4800f002a004421580a9165607dc28b80b71221040627d834281a307cc0ef40a990c630ca020c4e3046a08b428781f8807302a402080391e3d02a62558fd680ef1cbc291405d8ad6159c2b4886d23dd01360068008807b018c02e4009a0ba002c2c3804d00ee002494782188013002c7b28faf007a0134819815709ee177c1418269080236843ca82c3251a1a7435286a30012040c08086ad0d021d7c3688127098a16e4160808d035a316426585990dc61b9c36480db20220a54122823c80ef002c7b2804d2066055c2ef8faf09ee00f42008da11d36099c0bb833f033a0b0c35286a3020604040db86810ebe3bfc09384c501a202a462c404d80163d947d7804d03f61e54352868100ee3a6c3c88105025901de7d784f700163d9402681fb007a1004947905b0bb604fa026c12d1f5e002c7b281050332002c7b287910099002e6948077207e3ebc00586f703f6021c4c5407791f241741fc831320b1002e7d78cc3207e002c82b905d050240cc2ef8076801705c482c8faf09f6000c0ba905d07f20764005882302d640fa0bac175081e1f9a0bac17120b240fc1fb800309f63ebc37b81fb08f207fa0b8c313086105ae0b586f6813f086404f8f6481931774064413f83a21a8c3af927b025b09ec811409f9f5e40fc1e2905a80ef010417e407389f6077a02dc947180a098c5c74007800e2c7a02cc48f00b101360438e9a8063136426881de800f267429e400183ae13f400083110b2243a400a8191109e26ac1c280770345000627e83110b220c54000804d21d200540c8884f001e49f41fd850d250e4b040fd81df09d6172c8c185d90a96078409f864d00620f046a2818b0d1610b40fc81810bd20a147a58e5f076a0cfa000c4fd21d200540c8884f062216441f3802d001e49f418a80070dba26ac0eb838519be07ec0d185d90a6201dc94392c10b96460c92b83c1019e35140c5868b085a07e40c085e9050a016c73c82c10da61a04334800100e501de04f82d6800f001c27e90e9002a064442783110b221b744d581d7070a337c0fd81a30bb249a435186d100ee027e92b85cd013d01de93e81fb21d2005400783110782342c8cd818b06de07e42f48495050a076c753400789fa43a400a8191109e0c442c883e7001e49f403b82130dba26ac0eb838519be068c2a5822d0402033c685919b06de07e42e692570bd212540aa817702e213dc003812d1e7d01de03b817483231644183417589fa0c442c883e721d2003c93e831502ea07f43ca86a50d021b744d581d70346152c11685bd0322033c100c3c10776495c32691830b9a10e20fec59103f905d627e859124fa05d40fd8479100505d60ba800702aa089203bc077040205d627e831107ce05d203bc591000e055403b42018b2213dc27681fb040211e47fb407780ee07f60fd86dc80ef00f43ae807683e713ec11a41df800614da0e0c1c3038105ee0c7856e8233000c2b580bd0c96049449140e1808a07ca02dcfcd1da63f2402d8fa680633d140bd8f6f023203847ba84ff0062395c7ae804d09ee43a459b8ec5001e036409c8f7103be164436e9287045a440442b41df9eba00c472b804d04263de411a85ed12fd05ee7a280311cae3d740ef811d8b6e1bda08ccec51eee3d147ae81191ef2085408e8f6f06ce0fdc60e411d9e8a3b147ae81191ef2113c34e86551eee43f4006801106be04747b941199eba3b147bb80e11eea164408c800d06be0e147b941198062395c7ae8f451d8a04647bb411d8062395c0708f750f1e4ac43428f70823304741b38f6e81c33b1407080311cad03867a280e109ee0132070cf5d042603847bc8391023200741058f6f04ae05ec7b881fd1ee503861058f6f072214740708f5c8063087c7ba89211ede08747bc8f5d1d8a00341b3835d1eee3dcc0188f71009a3d142ed88ea843f24847b7820b84160d8c762421d843a3dd49478f6f010e08a47ae800d06aa02747b990df14a1087601a84fb0b220eec2939201013a3d72106c5ad04ed03867bc8f7501c20884037870f046a239208ec11d1edd082e0068f5c8407028400641df842608747a241db82ae0b020e1c7cd057a0ada0e0c5c516d506fe21188a8818f09a4063419393020abc5404189817a06242b684d4831306240b3418b846608b20c4c1bd076218743148035017a23ec266920b046617aa0c2c20d069619340b34181879e125202ec05d071d015600180bd00a902a605486de82eb05540b8416d8bfe) (ReplayFast.packedGroup 6 0x1784034407d8012084411f801f00fa073c34e86a903a6400411481e31d5a03646dd404f9fae002483f8211007242742ec806920fe3f5c01c80091e3e007c027800304c1013e0048211047e01f40e7869d0d52074c8008229009e3ab203ec4f72155013e108804f01b2445a034d09d1cd642a200fc0091fae04540fd80f7006a42a401c801520fe08bc00f909d013a140c0f191e10bb221ca00fc0f7006a005418d85ed01ee00d408a8015045e04245d5814100d200240de818d238602f46b6801f102e0e9435f89b90fba0d24301865101f901a60049141013900ae039800319bd00860348035010e00542f6814100fe43f403e80f101de02f466f8307016a02dc0158021001a17b40fd809d03c643e48c190d510e635ec3148167097a04cc206848f07ce052c14981a50a9e222c051869920f6421c18f908480d300d404380150bda01fc87e807d017a0e4445b806919be02d443980b713fe38742a78c09171e30140d680b9891a03e205bd15900ea09fc2d44069806a021c00a806903f640e481683fd06b502d600a82b4805700ac08b810d01e500be01780b5028a15340f98557016a06ec017c0b7016a05142a68365075a1bac01782610af205a438c80b8816f02dc1d640818102244205bc0b510b6027205ac0b5230602741d640b5816a0d940a292b102ce030c05b902c81874ac419d80b7813a43548c440b5828a02dc05a40bf9492236c1318a32816f02fc1b28145006202dc018837b067602743d985ed006209840fd920d00b6047410340bf86ca05141bc85790b2202fc787907b205a42147e283ab042a214c22740bf8b2215e41bc80b981720d9c7698ef71e221eac78c40b9a06a3f3484587ab213502de84290870bda176c02d902c816b343c958402f828a0d947878ea3005e02e405a858b205a036405b8b3d013902e67878ea3005e05142a68365019e258441880b79d4642141b6837920f60924110902c816b3a8c84283bb016a1c0c353929d1f8902d61b68379248641ea02ec05d13b102562e089d080d7292c06b8c0101ca251a00ac06b002a025449080b4812b02dc00a806b000602f40a187e5058a08c404a864f012610e205bc06b02a2005400790e90169025600a806b000608c405e814302a2007404a80b70f3e2eac084832b0356435406690fb0ade126c05a816d0e66469204ac06b012a005205bc06b002a02d48d28095000602f40a189530fca0b2c5a08429017e0f0c2f480df057d01c65198a470742325a035c071002a042c119405d937a02344d94015802a0172031c063044d005600a8143004a000c02ec071002b01ac05e801b00ba005408a80bd02ce00046958385017100560a880bd003643a400a805d05560c6c1fd893702360e440ac858c81372a6c0818a7a80d701741669279017a006c16681510726466c874800f04f6337c121833480bb06f402e80bd0036469457b82cd010e03d40a890e900224ac400a8013062a1fec685827b19be0c1c6a2836f064a499c39b405d82a202f400d90e9001e021c3fd91a519be07d407a848f0dba0564244402592a6009405b8025010e14fc0118812809711145584025804a012c04d4025858e0094025880f0b29012e05e85690ad6012c55181a102d5009605e801d00ba009443482730cba22ec035402580ba056416387e50fc2009204dca27059901762aa84b88097056402585130c960b32025c159126e0b1c4078159052e021c4c589370aaa1f9405e8595029e0174007804b21d2111c04e85b5049a0a040e286c3018619ac4e58a3d1272048404d82f280f324dc86d810906ae440201ec00300631b74115803109f61f4c899403181961b74115822909f64a3c01a84d519be4a4c01881c924ae256c01e818f071e0eec04e86c3032a002201ed25712b601e43268af715920eec01e838f003a0734906821b092e083c09e40cb819608a409281c909a90496092816302d702740044163806a142a00cc00f003207b43b8415d81ca182a0a6cd852335046e05e830719be13fc1c290e902363a42034c92100d104fe2ae82d4827312344494131941e12345594081955a020422941278232027203bc39100ed049601a83c0804f009c0b1411f801a21da029c20900a5040e12c82e882032abc4728a0f1546051c3a18a7481f303e448040ff890246a2054c55d087d024634e80af015a194a040c0591555010e1e08008808318bc07e85c71af5008e0118dde805b29ac15e897a801700b4023801b026202f40208043001e000c040864f153a050c0ae8125001645fc2b380908103126404088bf130e11ba033c0030a7900b601684fb00860054008800f085602a40dd822d15ca143c949827f01fe040c0fc8067029a495c21940ff808606ec43884fb15ca0104023800f0aea460c100800b0d860652054c02d0086011c05481690db902a608084fb032e11e203dc0030db900b6008802d008e010c020807b0a7e08d40548ecf141e2a8c07f80a111c902a6054802d008614fc0238041002201ec11a88ed130a283c07f88e50142056c72340ff8086351413f8851057502a6008802d008e010c020807b0a7e08d474b815b130901ee29f8e95205a3e9c81b81d103e21a7440688750caa2f5c9588685205d0106140800f002a00442158043008202f46a2827f00f607ec61980a901fe14f203dc07b0139)) (q (ReplayFast.packedGroup 6 0x46400b801f0c9e12b4044801d0576000c54e802d175600bc25e8471007e239454a8081036e17e41c5403f80060a72017c0030aaa154c0c681370a7e114a016c017003e2acc5c8825d1291005e1308017005a0054439802f00b600fc5978927009602fc5c8813b036207ec426809d16c20a4402680d504d602b406980af0246071a026c5fb02c218fc083855b23062e0a016c261059600fc5c880bf007e00bc49381b116c2012c31c8097005a02fc130809d007e12145c591210bda2bdc2e3853302f500b6025803f172218e423880bf124e00bc0d8809716c1005e04e826103c6005c162802c80972e3401fc015009e098c16c803f04c206dc0258c07017e01348fb8b4500a6058431e887f10f607ec0178e0d02760bac7838ed301aa1b9c08292690246024406d40538406013e48c8949017e013c006848d0175013e0d9802e809b09a40b0924f0db61a3c0d7800c80972d841318b74803f005404e856b0006007400f804b0125007e04e804d003e460c042401f800602748bf863518a2005c0fd8555046a08bc93e811f00de0184906801f018a01ac02780530b6e1fc2029c15d1b75013e5198a2b11b60ac4038404d800602742b5801d009708d41178061009348340f380318b2606a4434402f937a275413188c2805b00c41164029802200a400f8921003100a600c8029002a029c01a802d005e00d40089179001215344b089ef013a05348cd9183015624d2017c035014e00b448f80110012466c04e402d80220c0c26f841f0d76201a014c0110099008620480c8800f0054003401981ee004601781b5009600441c88019009e008401680290091012e010804f002201b4025898c8093014c0248b7f088a26ea029c04b130101260248a31033e12140e09193025248e2024c44512e2067c24281c3232604a412c899080430084016cb9116c200bc0da8011072200a62fd80ff0169008600c801100420e440168053033e1214155919304b20b9c0148099045a03044c882af159d00a61c88011005a014c242919305ce006412c8029033e0aac027807f004229c40968d45055226e4138827f0092019441b4053805a00bc0da8011009e0e440298a0b0bf602da029c019002200841c882cb162e08b428e80c100ae287a016c019009e00440108391005a286c1658b17045a14740608057145100b600c801100420e4401682ab00a62c5c04c822d0a3a015c06080a31341014e016801100321914027802f07221f445498161131a055c453843b2202014c39d402d809e00441c88c97090611fc55e804f00fe0b2c0a94019809e00441c880bd155e022c00c809900fa00b4603407d817a2922016c0bd033e0b9c3d44019872202f400c802d01860b9c05e89b7088a2df200cc3910032325c222807c8117004405e8391177e28e41738b68809f00bc027918302cd01f601783ec809f01f404582b9009e097c008839112fa464a045c07d005e06d402780110722022c04d855d04ca14a45b180b585ce28f204dc0110722287404d8af88117013c0fd8011072202f412a808b04a2026e1738adc80fb004402783910136027433f8b91072200bc0da867f00fa2bb204dc891149a120c5e8407d8aba14a408f404f8722004405e8c07149227545c682b9033d006605e897b140e067c4e24011805e2e2c0178c0300da032c01783910172004404d8019002200bc03680b901960e448c1807d156d0066036802f0172285c0088e390dbe1b5437382d9002a01b401780bd0ece262450b80cd036a0064544813b1522058406d80b523910066036802f142e03340108d450552212c0638a90802301b401780cd00fe008405e82ab037e17340688767003235141548271009e004405a883681a301b401782ab0172285c06680cb18b21b943b1839105f6160205cc0cb005e06d41c8825f01a20ae44bc80b91395034612f802f072223fc2ac855d23362c12066c0cd005e39c2066c0cb00da00bc066825f1025033601782a1036a0e4405e80cd096a1372066c02f036a0a8417785590aba03348cd8b1c819b00bc40986e50ec60e442fe40c183ca0302036c06d002a008411682350a1e0342036c021059608b4060806d162e0624299802f017a4a4c16b40c18132008458b8189059608b4297853303f203042b785c7019a004c13a8283025e306c08940cd80fe008441b800b0091026601082cb045a2c5c299807f005e02f42e681e91a8a0aa43638d0b009e061404c40cb817a00bc5ff40c3817a31b42228a06816f03fc51e40998dd20262027c383009e012205ac1891b09028e1578ada80fb04c433f898900fa2afa03fc0150042000411a802f00fe0a74409407f800217b2017c39100fe02740178afb07622f0c2b180bd179a2e044e581b3120100be03f8015004200bc0518235017a1cc405181bd24ae17346858216814702f415d8a850dba05fa017c07f013a00bc87e800f1a52000400a807f004202f466f823503ea088c48d402f805e01fc04e801510e900be03f809d002a0ec495885f7002243f4017848f08b60bfc05e8be7139e2f4c03e8b8480ff06f401088fa80fb06cc0af4069846a2ac2027c00b0221007e00f831b02d5007e00f816a8073005411a401f802a00e47eb800920fe084478f801f009e3ab406c88e4809f021c01cc04f1fae002483f821100723c7c84e807d2152) (ReplayFast.packedGroup 5 0x251409c8bcc804706cc31e801705da1b9c3478a490722008c2bb802717ce00945ff8445090a3264602843b02f2060c5f8815702aa069c07191791289009e2458f62804b005c0118577072201642478bf1075210f46024023872229245e680a1128a004407b40198022006200fc05d12e9004600a8921006a005c014808703f6007c15a8011238602f401182990d8615344b089ef0932148c3e58495000a0d246c2812b00ed008e01a80ed010e07ec00b80cf00463ea477c817d2019008e04381fb002e033c0f88ecf021e3e7a00fd02d10020dda009c0030025003e15591f710e5001600282bd001e000c4ea400f800a003c15e88c307463872007c2bd13b226cc15e80bd13aa21cc15d81290f32157432182ab002e1c044ba82ed011a1b7c13480dd221a0252002c01713ae30240d98e1d16ee17ec8e7848d1495000e00a8923000600141c8800f12a6007c0b78084803f00141c88022800b00940cb801f0b2600142b4800f071e066c1d780bd003a15542a9813716810096002801f004a005405e801d124600ac013856900760184906803103d621ca015c555002a153405e801d1246001400f83af001e1e945a081350936343c0154027817a0224013402b803e005c2c8800f0af2005474a9037205e0c747d34027800a007c1d78591002a14fc4918812800b0014012c0170012164400a81bb0a7e005c49188b71561001600f85911242003c2bc8015100a07ec00b8197000a40b481b8fa7205e023c6124005803e005440280250b2208bc2c9858b00de154c2aa80bd03aa007400280271b76059440d81eb0bfd009e01380b101662bf2002c01717062e3c5c88aed16c218dc2fd8b210ac6091c35a80050b822cbc3628b86804f005c0db80eb0cea19dc89786e50ed62c2c5908bde804b164400a822f00c2162c05e801d0091007e00b8008801f000c0078025000600bc0138108801f000c00f800f002a0424117400f803e164c0018015001e04242d0806302b22a748a48818801f007c00180150aaa12e4491816921d2003c1988a9d1681007e00f8003005e009e01691010055007e04385930b1602f400e80150aaa154c186807912aa05a48d28d29003e009c0ee402f802a0152016c4250006146400a85550056154c106402b802a215c117401389fe43f42ab854b241e011c02280130a160e1400a802d00561934020402d872208d429f881f21f606e4080401f802a0a0a00bc017013a00448cd91830c3a461c0428028802f005400b801f218a027200fc02d005e00fc3d08017003e00b401f881304ba39c2017c017003e00bc4a1403f824e005a017caad04ba2e2a016c017013a))) (q (q (ReplayFast.packedGroup 4 0x4613f827b002e00342de801e801b2484006803d0022018400d82b4801b0054024803d056a0034009802700c2460c01240278032029c017803d001a00fc75a802d0722010c15a81d50046051c09f86b30069009601281f8801b006401e803f001a005c40680170046027c0028030801b00f40068b81004e027a01fc04105063614326817f03b9009e053806f03e20014013402f805e012c0238aa2805b2bb457d802d0046001c2268a1e803f0a0c1348017003d000600b800080630e8c01a400793b200c40038c03046e09941598ab30b9a4482018ca4d0062008c5c887df0dce19e434786470362005c5e880a1007e039c0748155030605ca003c4ad0031000e00180068097000c557401b8006006a01fc003007d00a6001805e8027000c0144009877e3eaa000c0150026002400080450bda22dc29f8068804f009c00b902c80934a3c02240279242009a023cab3141e113454a40258006337a00cc003002e006401240138032004a022c01901c1010e00c8050808300640e6403f80321c7a00ec01d10dd00ee00c8082806b0064493403180322522017c01911c900b600c88f0805700644a3402980320eea00ec01900390046008920c8047000c0114027802e3a52012c50b0085008e60389d5171a005c5248023036618f417686e70052) (ReplayFast.packedGroup 3 0x4bc3e9800d004e157401288cd007a004a012c00d0c7200942fa8599014a1d842bf401f802e0b2c008801902ae007a016c29d005d003e007802c804f20dc016400980123ed2012c0091a6100760048fa8803300247a14013801239a2008c0091f4d00367db8009801201ec00a800d0a7e00bc004c001002e00240068608801300240088015001a009a004c019002a009427d8001006607ec0e586a50dea19a40099257003a15340048017116221d4648899f20750026000803303f600240e5402780ea08b2004c6a50cd20054006822d006607ec008801700ea0dc46488008804b003401c401b840a03ea009c00d0005)) (q (ReplayFast.packedGroup 2 0x3c0ea806f000a02a2003c0070002000c01e8007802e005411a8011001200640fd8045003a00dc010800c800300542f68001005e021c00d4001802e000400e800d07fa001c5c28017003e002c1658011139e056c1578013167e00ec2e68148800f007c0058007002e1b64000801d0596147401185d907ce) (ReplayFast.packedGroup 1 0xa80030002019c0164003802e001c00580050002005403984fb00060044439850f005100160118009000200342ed802b002a08bc0088235171e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25929 : (runProg 6 (evenMask 217) (s25929,get4 s25929 0) p25929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h118 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u94 (R u86 Z1111 86) 94) 118)
  have u70 := (R u118 (R u94 (R u86 Z1122 86) 94) 118)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4186 u78 78) u126 126),Z7355,(R u1 Z3 1)⟩,⟨Z973,(R Z5051 u76 76),Z973,Z973⟩,⟨(R u44 Z2152 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3164 127),Z6580,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4582 u36 36) u100 100),Z7646,(R Z188 u76 76)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5235 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2362,Z5960,Z2362,Z2362⟩,⟨Z3418,Z6767,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z408 1),(R Z4812 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5467 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6103 u82 82),Z2594,Z2594⟩,⟨Z3649,(R (R Z6955 u70 70) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4925 u76 76) u93 93),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2010,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),Z2010,Z2010⟩,⟨(R Z2882 u54 54),(R Z6290 u122 122),(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3875,Z7133,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R Z7493 u88 88),(R u65 Z28 65)⟩,⟨Z989,(R Z5094 u78 78),Z989,Z989⟩,⟨(R u44 Z2198 44),(R Z5803 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3252 127),(R Z6628 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z262,Z4668,Z7744,Z262⟩,⟨Z1388,(R (R Z5267 u96 96) u126 126),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6003,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,(R (R Z6805 u88 88) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z460,(R Z4845 u93 93),Z460,Z460⟩,⟨(R Z1786 u36 36),Z5506,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2669,Z6160,Z2669,Z2669⟩,⟨Z3697,(R Z6997 u70 70),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4965 u76 76) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2045,(R Z5728 u96 96),Z2045,Z2045⟩,⟨(R u49 Z2929 49),(R Z6373 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3982,(R (R Z7190 u82 82) u85 85),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4490 u93 93),(R Z7525 u88 88),(R u1 Z45 1)⟩,⟨Z1130,(R (R (R Z5150 u36 36) u78 78) u100 100),Z1130,Z1130⟩,⟨(R u44 Z2255 44),Z5825,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3270 63),(R Z6707 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4740 u76 76) u96 96),Z7812,(R u79 Z334 79)⟩,⟨(R Z1418 u26 26),Z5299,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3559,(R (R Z6884 u70 70) u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4863 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1894,(R (R Z5611 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2700,(R Z6198 u82 82),Z2700,Z2700⟩,⟨Z3741,(R (R Z7038 u82 82) u85 85),Z3741,Z3741⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5004 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5752 u96 96) u126 126),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z3024 63),Z6438,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4036,(R Z7221 u82 82),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4548 u96 96),(R Z7561 u88 88),(R u65 Z117 65)⟩,⟨Z1201,(R Z5174 u78 78),Z1201,Z1201⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3327,Z6745,Z3327,Z3327⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5447 u93 93),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6071 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3615,(R (R Z6914 u70 70) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z621 15),Z4892,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1935,(R (R (R (R Z5653 u36 36) u93 93) u96 96) u100 100),Z1935,Z1935⟩,⟨(R u63 Z2824 63),(R (R Z6232 u82 82) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3826,(R Z7086 u88 88),Z3826,Z3826⟩⟩,⟨⟨Z941,(R (R Z5025 u76 76) u102 102),Z941,Z941⟩,⟨Z2133,(R (R Z5768 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u44 Z3091 44),Z6538,(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨(R Z4098 u76 76),(R Z7265 u82 82),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4214 u36 36) u100 100),Z7370,(R u1 Z12 1)⟩,⟨Z977,(R Z5058 u78 78),Z977,Z977⟩,⟨Z2156,(R (R (R Z5788 u36 36) u100 100) u126 126),Z2156,Z2156⟩,⟨(R (R Z3203 u30 30) u54 54),(R Z6598 u122 122),(R (R Z3203 u30 30) u54 54),(R (R Z3203 u30 30) u54 54)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4596 u102 102),Z7653,(R (R Z192 u76 76) u100 100)⟩,⟨Z1344,Z5243,Z1344,Z1344⟩,⟨Z2366,Z5968,Z2366,Z2366⟩,⟨Z3452,(R (R Z6779 u85 85) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z421 1),Z4830,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1734 u36 36),(R (R Z5471 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2621 113),Z6130,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3665,(R Z6961 u70 70),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z741 15),(R Z4933 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2024,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2024,Z2024⟩,⟨(R u118 Z2886 118),(R Z6311 u85 85),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3880,(R Z7151 u122 122),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4426 u96 96),(R Z7498 u88 88),(R u65 Z32 65)⟩,⟨Z1006,(R (R Z5101 u78 78) u126 126),Z1006,Z1006⟩,⟨(R Z2236 u108 108),(R Z5807 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3257 127),Z6640,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4692 u126 126),Z7751,(R Z272 u22 22)⟩,⟨Z1393,(R (R Z5271 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,Z6826,Z3498,Z3498⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4850 u96 96) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1791,(R (R Z5589 u93 93) u102 102),Z1791,Z1791⟩,⟨(R Z2673 u36 36),(R Z6170 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3704,(R Z7005 u70 70),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4982 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2052 u36 36),(R Z5736 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2955 113),(R Z6379 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4000,(R (R Z7205 u82 82) u88 88),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4510 u93 93) u126 126),(R Z7531 u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1176 u85 85) u88 88),(R (R (R Z5154 u36 36) u78 78) u100 100),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5831 u126 126),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3274 63),(R Z6719 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4744 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1429,Z5307,Z1429,Z1429⟩,⟨(R u49 Z2515 49),(R (R Z6043 u70 70) u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,(R Z6893 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1912,(R (R (R Z5616 u36 36) u100 100) u126 126),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6203 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3761,(R Z7044 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2105,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z6455,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4046 u126 126),(R Z7230 u82 82),(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4556 u36 36) u100 100) u102 102),Z7569,(R u65 Z128 65)⟩,⟨Z1235,(R Z5188 u78 78),Z1235,Z1235⟩,⟨Z2343,(R Z5870 u126 126),Z2343,Z2343⟩,⟨Z3357,(R (R Z6750 u82 82) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z377,Z4781,Z377,Z377⟩,⟨(R Z1628 u30 30),(R Z5452 u93 93),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2538 113),(R Z6076 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3619,(R Z6922 u70 70),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z659 79),(R Z4900 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1945 u54 54),(R (R Z5660 u93 93) u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z2840 127),Z6246,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3832,(R Z7091 u88 88),Z3832,Z3832⟩⟩,⟨⟨Z951,(R Z5030 u76 76),Z951,Z951⟩,⟨(R u44 Z2137 44),(R (R Z5772 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3119 u122 122),Z6543,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R Z4108 u76 76),(R Z7275 u82 82),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4330 u36 36) u100 100),(R (R Z7404 u85 85) u88 88),(R u65 Z20 65)⟩,⟨Z981,(R (R Z5064 u78 78) u102 102),Z981,Z981⟩,⟨Z2180,(R Z5794 u102 102),Z2180,Z2180⟩,⟨(R u63 Z3236 63),Z6603,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4618 u102 102) u126 126),Z7663,(R u1 Z201 1)⟩,⟨Z1364,(R Z5254 u93 93),Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u126 126),Z5978,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3458,(R (R Z6792 u85 85) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z440 65),Z4835,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5479 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6142,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3682,(R Z6973 u70 70),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4954 u76 76) u93 93),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2030,(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126),Z2030,Z2030⟩,⟨(R u118 Z2897 118),(R Z6350 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3885,(R Z7169 u122 122),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4438,(R Z7504 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5136 u78 78) u93 93),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2241,(R Z5811 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3261 127),Z6663,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4714,Z7763,(R u15 Z308 15)⟩,⟨Z1401,(R (R Z5275 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 Z2466 44),(R Z6025 u122 122),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3524,(R Z6847 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u90 Z505 90),(R Z4855 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1813 u100 100),(R (R Z5599 u96 96) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,(R (R Z6177 u82 82) u88 88),Z2684,Z2684⟩,⟨Z3729,(R Z7013 u70 70),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4991 u76 76) u93 93) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2065,(R (R Z5742 u96 96) u126 126),Z2065,Z2065⟩,⟨Z2977,(R Z6390 u88 88),Z2977,Z2977⟩,⟨(R Z4008 u96 96),(R (R Z7209 u82 82) u88 88),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4518 u96 96) u102 102),(R Z7542 u88 88),(R u1 Z100 1)⟩,⟨Z1187,(R (R Z5158 u78 78) u102 102),Z1187,Z1187⟩,⟨Z2303,Z5838,Z2303,Z2303⟩,⟨(R (R Z3316 u96 96) u126 126),Z6732,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z354,(R Z4748 u76 76),Z354,Z354⟩,⟨Z1465,(R Z5432 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z6054 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3585,(R (R Z6904 u70 70) u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u44 Z569 44),Z4877,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1920 u102 102),(R Z5621 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3765,(R Z7054 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2112,(R (R (R (R Z5760 u36 36) u100 100) u102 102) u126 126),Z2112,Z2112⟩,⟨(R u127 Z3057 127),Z6467,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z4078 u76 76) u96 96),(R (R Z7237 u82 82) u122 122),(R (R Z4078 u76 76) u96 96),(R (R Z4078 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4568 u36 36) u100 100),Z7591,Z158⟩,⟨(R u90 Z1264 90),(R Z5210 u93 93),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2348,Z5915,Z2348,Z2348⟩,⟨Z3378,(R Z6755 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z397,(R (R Z4803 u36 36) u100 100),Z397,Z397⟩,⟨Z1659,(R Z5458 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6087 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3635,(R Z6928 u70 70),Z3635,Z3635⟩⟩,⟨⟨Z689,(R (R (R Z4909 u76 76) u78 78) u93 93),Z689,Z689⟩,⟨Z1989,(R (R (R Z5664 u36 36) u93 93) u100 100),Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z6260,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3848,Z7109,Z3848,Z3848⟩⟩,⟨⟨Z964,(R Z5034 u76 76),Z964,Z964⟩,⟨Z2144,(R (R Z5776 u36 36) u100 100),Z2144,Z2144⟩,⟨(R (R Z3123 u108 108) u122 122),Z6555,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,⟨(R (R Z4142 u78 78) u93 93),(R Z7310 u88 88),(R (R Z4142 u78 78) u93 93),(R (R Z4142 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4338,(R Z7450 u85 85),(R u65 Z24 65)⟩,⟨Z985,(R Z5070 u78 78),Z985,Z985⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5798 u102 102),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3248 127),Z6618,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4644,(R Z7677 u122 122),(R (R Z244 u70 70) u85 85)⟩,⟨Z1370,(R Z5262 u96 96),Z1370,Z1370⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5996,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3465,(R Z6798 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4839 u36 36) u93 93) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1763 u102 102),Z5496,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),Z6155,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3690,(R Z6979 u70 70),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z749 79),(R Z4958 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2038,(R (R Z5722 u96 96) u102 102),Z2038,Z2038⟩,⟨(R u49 Z2914 49),(R Z6367 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨(R Z3939 u102 102),(R Z7178 u82 82),(R Z3939 u102 102),(R Z3939 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4470 u93 93) u96 96),(R (R Z7511 u88 88) u122 122),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R (R Z5145 u78 78) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2248 44),(R (R Z5815 u102 102) u126 126),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3266 63),Z6692,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4733 u76 76) u78 78),Z7799,(R u15 Z318 15)⟩,⟨Z1411,(R Z5282 u102 102),Z1411,Z1411⟩,⟨(R Z2501 u108 108),(R Z6030 u70 70),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3545,Z6866,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1871,(R (R Z5607 u96 96) u126 126),Z1871,Z1871⟩,⟨(R Z2696 u100 100),(R Z6186 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3735,(R (R Z7021 u70 70) u122 122),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5000 u76 76) u93 93),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5748 u96 96),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),Z6410,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z4018,(R Z7215 u82 82),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4534 u96 96),(R Z7548 u88 88),(R u1 Z104 1)⟩,⟨Z1191,(R (R Z5162 u78 78) u102 102),Z1191,Z1191⟩,⟨Z2319,Z5848,Z2319,Z2319⟩,⟨Z3323,Z6739,Z3323,Z3323⟩⟩,⟨⟨Z365,(R (R Z4757 u78 78) u96 96),Z365,Z365⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5441,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6064 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3593,(R (R Z6909 u70 70) u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u44 Z583 44),(R Z4882 u126 126),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1928,Z5635,Z1928,Z1928⟩,⟨Z2806,(R Z6222 u82 82),Z2806,Z2806⟩,⟨Z3794,(R Z7079 u85 85),Z3794,Z3794⟩⟩,⟨⟨Z935,(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),Z935,Z935⟩,⟨Z2121,(R (R Z5764 u36 36) u100 100),Z2121,Z2121⟩,⟨Z3071,(R Z6491 u122 122),Z3071,Z3071⟩,⟨(R (R Z4085 u76 76) u102 102),(R Z7253 u82 82),(R (R Z4085 u76 76) u102 102),(R (R Z4085 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4576 u36 36) u100 100),(R Z7622 u122 122),(R Z166 u36 36)⟩,⟨(R Z1287 u93 93),Z5214,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2356,(R Z5955 u70 70),Z2356,Z2356⟩,⟨Z3397,(R Z6760 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4807,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5463 u96 96) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6092 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3642,(R (R Z6949 u70 70) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4917 u76 76) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2004,(R Z5699 u93 93),Z2004,Z2004⟩,⟨Z2859,Z6272,Z2859,Z2859⟩,⟨Z3866,Z7115,Z3866,Z3866⟩⟩,⟨⟨Z969,(R Z5043 u76 76),Z969,Z969⟩,⟨(R u44 Z2148 44),(R (R Z5780 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3127 63),Z6560,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R (R Z4154 u78 78) u102 102),Z7333,(R (R Z4154 u78 78) u102 102),(R (R Z4154 u78 78) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4194,Z7359,(R u1 Z5 1)⟩,⟨Z974,(R Z5052 u76 76),Z974,Z974⟩,⟨Z2153,(R (R (R Z5785 u36 36) u100 100) u126 126),Z2153,Z2153⟩,⟨(R (R Z3175 u93 93) u126 126),Z6588,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4584 u36 36) u100 100),Z7648,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5236 u96 96),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2363,(R Z5962 u82 82),Z2363,Z2363⟩,⟨Z3420,Z6772,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z411 1),(R Z4826 u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1712,(R (R Z5468 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6106,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3651,(R (R Z6956 u70 70) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4926 u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2013,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2013,Z2013⟩,⟨(R Z2883 u54 54),(R Z6291 u122 122),(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3877,Z7134,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4366 u126 126),(R Z7494 u88 88),(R u65 Z29 65)⟩,⟨Z990,(R Z5098 u78 78),Z990,Z990⟩,⟨Z2229,(R Z5804 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3253 127),Z6631,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z265,Z4676,Z7745,Z265⟩,⟨Z1389,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3493,Z6819,Z3493,Z3493⟩⟩,⟨⟨Z470,(R Z4847 u93 93),Z470,Z470⟩,⟨(R Z1787 u36 36),(R Z5507 u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6166 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3699,(R Z6998 u70 70),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4979 u76 76) u93 93),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2046,(R Z5730 u96 96),Z2046,Z2046⟩,⟨(R u49 Z2932 49),(R Z6374 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3990,(R (R Z7192 u82 82) u85 85),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4498 u93 93),(R Z7527 u88 88),(R u65 Z63 65)⟩,⟨Z1132,(R (R (R Z5151 u36 36) u78 78) u100 100),Z1132,Z1132⟩,⟨(R u44 Z2258 44),Z5826,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3271 63),(R Z6713 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7839 u122 122),(R u79 Z335 79)⟩,⟨(R Z1420 u26 26),(R Z5302 u126 126),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2510 49),(R Z6038 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3560,(R (R Z6887 u70 70) u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4864 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1896,(R (R Z5613 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u49 Z2713 49),(R Z6199 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3756,(R (R Z7039 u82 82) u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5008 u76 76) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6446 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4038,(R (R Z7226 u82 82) u122 122),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4550 u96 96) u126 126),(R (R Z7563 u88 88) u122 122),(R u65 Z118 65)⟩,⟨Z1202,(R (R Z5177 u78 78) u126 126),Z1202,Z1202⟩,⟨Z2330,(R Z5861 u126 126),Z2330,Z2330⟩,⟨Z3343,(R Z6747 u122 122),Z3343,Z3343⟩⟩,⟨⟨Z374,(R Z4773 u96 96),Z374,Z374⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5448 u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6072 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3616,(R (R (R Z6916 u70 70) u82 82) u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z622 15),(R Z4893 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1937,(R (R (R Z5654 u93 93) u96 96) u102 102),Z1937,Z1937⟩,⟨(R u63 Z2826 63),(R Z6238 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3829,(R Z7087 u88 88),Z3829,Z3829⟩⟩,⟨⟨Z948,(R (R Z5026 u76 76) u102 102),Z948,Z948⟩,⟨Z2134,(R (R Z5769 u36 36) u100 100),Z2134,Z2134⟩,⟨Z3106,Z6539,Z3106,Z3106⟩,⟨(R Z4100 u76 76),(R Z7268 u82 82),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4218 u102 102),(R (R Z7399 u85 85) u88 88),(R u1 Z15 1)⟩,⟨Z978,(R (R Z5061 u78 78) u93 93),Z978,Z978⟩,⟨Z2167,(R Z5789 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3233 63),(R Z6599 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4598 u102 102),Z7656,(R (R Z193 u76 76) u100 100)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2367,(R Z5970 u85 85),Z2367,Z2367⟩,⟨Z3454,(R Z6784 u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z426 1),Z4831,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1735 u36 36),(R (R (R Z5472 u36 36) u100 100) u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2622 113),Z6134,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3670,(R Z6967 u70 70),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z742 79),(R Z4935 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2027,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2027,Z2027⟩,⟨(R u118 Z2888 118),(R Z6336 u85 85),(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3881,(R Z7157 u122 122),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4428 u96 96),(R (R Z7500 u88 88) u122 122),(R u65 Z34 65)⟩,⟨Z1016,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1016,Z1016⟩,⟨(R Z2237 u108 108),(R Z5808 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3258 127),Z6643,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z300,Z4696,(R Z7753 u122 122),Z300⟩,⟨Z1394,(R (R Z5272 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,(R Z6828 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R Z484 u26 26),(R Z4851 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1808,(R Z5595 u93 93),Z1808,Z1808⟩,⟨Z2678,(R Z6172 u82 82),Z2678,Z2678⟩,⟨Z3706,(R Z7009 u70 70),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z760 15),(R Z4987 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2055 u36 36),(R (R Z5737 u96 96) u126 126),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2956 113),(R Z6386 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4002 u93 93),(R (R Z7206 u82 82) u88 88),(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4514 u36 36) u96 96) u100 100),(R Z7535 u88 88),Z88⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R (R Z5155 u36 36) u78 78) u100 100),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5833,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3295 127),(R Z6723 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4745 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1435 90),Z5308,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),(R (R Z6046 u70 70) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3578,(R (R Z6900 u70 70) u122 122),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z556 79),(R Z4870 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1913,(R Z5618 u102 102),Z1913,Z1913⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6206 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3762,(R Z7049 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2107,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z6458,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4048 u126 126),(R Z7231 u82 82),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4560 u36 36) u100 100),Z7572,(R u65 Z129 65)⟩,⟨Z1247,(R Z5190 u78 78),Z1247,Z1247⟩,⟨Z2344,(R Z5871 u126 126),Z2344,Z2344⟩,⟨Z3359,(R Z6751 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z378,Z4800,Z378,Z378⟩,⟨(R Z1629 u30 30),(R (R Z5453 u93 93) u126 126),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2540 113),(R Z6078 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3620,(R Z6923 u70 70),Z3620,Z3620⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4901,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1950 u54 54),(R (R Z5661 u93 93) u96 96),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2841 127),Z6248,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3842,(R Z7092 u88 88),Z3842,Z3842⟩⟩,⟨⟨Z952,(R Z5031 u76 76),Z952,Z952⟩,⟨(R u44 Z2138 44),(R (R (R Z5773 u36 36) u100 100) u126 126),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6546,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,⟨(R Z4116 u76 76),(R (R Z7291 u82 82) u122 122),(R Z4116 u76 76),(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4332 u36 36) u100 100),(R (R Z7408 u85 85) u88 88),(R u65 Z21 65)⟩,⟨Z982,(R Z5067 u78 78),Z982,Z982⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5795 u102 102) u126 126),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3238 63),Z6604,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4634,Z7669,(R u1 Z213 1)⟩,⟨Z1366,(R (R Z5257 u93 93) u126 126),Z1366,Z1366⟩,⟨(R (R Z2396 u78 78) u102 102),Z5982,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3460,(R Z6793 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z441 65),Z4836,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5484,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6143,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3684,(R Z6974 u70 70),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4955 u76 76) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2032,(R (R Z5717 u96 96) u102 102),Z2032,Z2032⟩,⟨(R u118 Z2899 118),(R Z6354 u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3886,(R Z7171 u122 122),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4454,(R Z7505 u88 88),(R u1 Z38 1)⟩,⟨(R Z1021 u88 88),(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2243 44),(R Z5812 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3263 127),(R Z6671 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4716,(R Z7765 u122 122),(R u15 Z309 15)⟩,⟨Z1402,(R (R (R Z5276 u36 36) u100 100) u126 126),Z1402,Z1402⟩,⟨(R u44 Z2467 44),(R Z6026 u122 122),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3536,(R Z6855 u122 122),Z3536,Z3536⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4856 u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1814 u100 100),(R Z5604 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2688,(R (R Z6178 u82 82) u88 88),Z2688,Z2688⟩,⟨Z3730,(R (R Z7015 u70 70) u122 122),Z3730,Z3730⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R (R Z4992 u36 36) u76 76) u93 93) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2066,(R Z5745 u96 96),Z2066,Z2066⟩,⟨Z2986,(R Z6391 u88 88),Z2986,Z2986⟩,⟨(R (R Z4010 u36 36) u100 100),(R (R Z7211 u82 82) u88 88),(R (R Z4010 u36 36) u100 100),(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4520 u96 96) u102 102),(R Z7543 u88 88),(R u1 Z101 1)⟩,⟨Z1188,(R (R Z5159 u78 78) u102 102),Z1188,Z1188⟩,⟨Z2304,Z5840,Z2304,Z2304⟩,⟨Z3317,(R Z6734 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z356,(R Z4749 u76 76),Z356,Z356⟩,⟨(R Z1470 u30 30),(R (R Z5433 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2527 113),(R Z6055 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3586,(R (R Z6905 u70 70) u82 82),Z3586,Z3586⟩⟩,⟨⟨Z579,Z4878,Z579,Z579⟩,⟨(R Z1922 u102 102),(R Z5623 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6212 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3773,(R Z7067 u122 122),Z3773,Z3773⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2113,(R (R Z5761 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u127 Z3061 127),Z6482,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z4080 u76 76) u96 96),(R Z7248 u82 82),(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4570 u36 36) u100 100),(R Z7596 u122 122),Z162⟩,⟨(R u90 Z1265 90),(R Z5211 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2350,Z5938,Z2350,Z2350⟩,⟨Z3380,(R Z6756 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4804 u102 102),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6088 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3637,(R (R Z6936 u70 70) u85 85),Z3637,Z3637⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4910 u76 76) u78 78) u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1990,(R (R (R Z5667 u36 36) u93 93) u100 100),Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z6262,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3849,Z7110,Z3849,Z3849⟩⟩,⟨⟨Z965,(R Z5039 u76 76),Z965,Z965⟩,⟨Z2145,(R (R Z5777 u36 36) u100 100),Z2145,Z2145⟩,⟨Z3124,Z6556,Z3124,Z3124⟩,⟨(R (R Z4146 u78 78) u96 96),(R Z7313 u88 88),(R (R Z4146 u78 78) u96 96),(R (R Z4146 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4340,(R (R Z7452 u85 85) u122 122),(R u65 Z25 65)⟩,⟨Z986,(R (R Z5072 u78 78) u126 126),Z986,Z986⟩,⟨Z2189,(R Z5800 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3249 127),Z6619,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z249,(R Z4646 u126 126),Z7682,Z249⟩,⟨Z1375,(R Z5264 u96 96),Z1375,Z1375⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨Z3467,(R Z6799 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z450 65),(R Z4841 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨Z2645,Z6156,Z2645,Z2645⟩,⟨Z3691,(R Z6992 u70 70),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z751 79),(R Z4962 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2039,(R (R Z5723 u96 96) u102 102),Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R Z6368 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3974 u76 76),(R Z7181 u82 82),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4474 u36 36) u93 93) u100 100),(R Z7522 u88 88),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R (R Z5146 u78 78) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2249 44),(R (R Z5816 u102 102) u126 126),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3267 63),(R Z6699 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4736 u76 76),Z7800,(R u15 Z320 15)⟩,⟨Z1412,(R Z5283 u102 102),Z1412,Z1412⟩,⟨(R Z2502 u108 108),(R Z6031 u70 70),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3546,(R Z6868 u122 122),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4860 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1873,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1873,Z1873⟩,⟨(R Z2697 u100 100),(R Z6187 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3737,(R (R Z7026 u70 70) u122 122),Z3737,Z3737⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5001 u76 76) u93 93) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5749 u96 96) u126 126),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),Z6414,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z4022,(R Z7217 u82 82),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z113,(R Z4538 u96 96),(R Z7549 u88 88),Z113⟩,⟨Z1192,(R (R Z5163 u78 78) u102 102),Z1192,Z1192⟩,⟨Z2326,(R Z5849 u126 126),Z2326,Z2326⟩,⟨Z3324,Z6740,Z3324,Z3324⟩⟩,⟨⟨Z366,(R (R (R Z4758 u36 36) u78 78) u100 100),Z366,Z366⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5442 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6066 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3595,(R (R Z6910 u70 70) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u44 Z585 44),Z4883,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1929,Z5647,Z1929,Z1929⟩,⟨(R u63 Z2814 63),(R Z6223 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3799,(R (R Z7081 u85 85) u122 122),Z3799,Z3799⟩⟩,⟨⟨Z936,(R (R Z5021 u76 76) u102 102),Z936,Z936⟩,⟨Z2122,(R (R Z5765 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u44 Z3085 44),(R Z6492 u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨(R (R Z4087 u76 76) u102 102),(R Z7254 u82 82),(R (R Z4087 u76 76) u102 102),(R (R Z4087 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4577 u36 36) u100 100),Z7643,(R Z167 u36 36)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5218,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2358,Z5957,Z2358,Z2358⟩,⟨Z3399,(R Z6761 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R Z404 u88 88),Z4809,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6098 u70 70) u122 122),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3644,(R (R Z6950 u70 70) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4918 u76 76) u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2006,(R Z5700 u93 93),Z2006,Z2006⟩,⟨Z2878,Z6278,Z2878,Z2878⟩,⟨Z3868,(R Z7117 u122 122),Z3868,Z3868⟩⟩,⟨⟨Z970,(R Z5045 u76 76),Z970,Z970⟩,⟨(R u44 Z2149 44),(R (R Z5781 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3128 63),(R Z6566 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4158 u78 78),Z7336,(R Z4158 u78 78),(R Z4158 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4206 u93 93),(R Z7361 u122 122),(R u1 Z6 1)⟩,⟨Z975,(R Z5054 u76 76),Z975,Z975⟩,⟨Z2154,(R (R Z5786 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z3200 u30 30),Z6590,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4590 u102 102),Z7649,(R Z190 u100 100)⟩,⟨Z1341,(R (R Z5237 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2364,(R Z5964 u82 82),Z2364,Z2364⟩,⟨Z3434,Z6776,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z414 1),(R Z4827 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1729,(R (R Z5469 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u49 Z2598 49),(R Z6114 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3661,(R (R (R Z6958 u70 70) u88 88) u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2015,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2015,Z2015⟩,⟨Z2884,(R Z6292 u122 122),Z2884,Z2884⟩,⟨Z3878,(R Z7136 u122 122),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4368 u126 126),(R Z7495 u88 88),(R u65 Z30 65)⟩,⟨Z1004,(R Z5099 u78 78),Z1004,Z1004⟩,⟨Z2230,(R Z5805 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3254 127),Z6638,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4680,(R Z7747 u122 122),(R Z268 u22 22)⟩,⟨Z1390,(R (R Z5269 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3495,Z6822,Z3495,Z3495⟩⟩,⟨⟨Z472,(R (R Z4848 u93 93) u126 126),Z472,Z472⟩,⟨(R Z1788 u36 36),(R Z5508 u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6167 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3701,(R Z7001 u70 70),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4980 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,(R (R Z5731 u96 96) u126 126),Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R Z6375 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3992,(R (R Z7202 u82 82) u88 88),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4502 u93 93),(R Z7528 u88 88),(R u65 Z65 65)⟩,⟨Z1141,(R (R (R Z5152 u36 36) u78 78) u100 100),Z1141,Z1141⟩,⟨(R u44 Z2261 44),(R Z5827 u126 126),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3272 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4742 u76 76) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1422 90),Z5303,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2511 49),(R Z6040 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3561,(R Z6889 u70 70),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4865 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1897,(R (R Z5614 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2718 49),(R Z6200 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3758,(R Z7041 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5009 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z6448 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4042,(R Z7228 u82 82),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4552 u96 96) u126 126),(R (R Z7565 u88 88) u122 122),(R u65 Z126 65)⟩,⟨(R Z1205 u22 22),(R (R Z5186 u78 78) u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2338,Z5864,Z2338,Z2338⟩,⟨Z3351,(R Z6748 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z375,(R (R Z4774 u36 36) u100 100),Z375,Z375⟩,⟨Z1624,(R Z5450 u93 93),Z1624,Z1624⟩,⟨(R u113 Z2536 113),(R Z6074 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3617,(R (R Z6918 u70 70) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z634 15),Z4894,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1939,(R (R Z5658 u93 93) u96 96),Z1939,Z1939⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3830,(R Z7088 u88 88),Z3830,Z3830⟩⟩,⟨⟨Z949,(R (R Z5027 u76 76) u102 102),Z949,Z949⟩,⟨Z2135,(R (R Z5770 u36 36) u100 100),Z2135,Z2135⟩,⟨Z3115,Z6540,Z3115,Z3115⟩,⟨(R Z4104 u76 76),(R Z7269 u82 82),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4238,(R (R Z7401 u85 85) u88 88),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5062 u78 78) u96 96),Z979,Z979⟩,⟨Z2169,(R Z5790 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3234 63),(R Z6600 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z194,(R Z4606 u102 102),(R Z7659 u122 122),Z194⟩,⟨Z1356,(R Z5246 u126 126),Z1356,Z1356⟩,⟨Z2368,(R Z5974 u88 88),Z2368,Z2368⟩,⟨Z3455,(R Z6785 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z434 65),Z4832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1736 u36 36),(R Z5477 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),Z6139,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3675,(R (R Z6970 u70 70) u122 122),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4936 u76 76) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2028,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2028,Z2028⟩,⟨Z2891,(R Z6338 u85 85),Z2891,Z2891⟩,⟨Z3882,Z7159,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4432 u36 36) u100 100),(R Z7502 u88 88),Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5118 u78 78) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2238 u108 108),(R Z5809 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),(R Z6651 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4704,Z7755,(R u15 Z302 15)⟩,⟨Z1399,(R (R Z5273 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2454,Z6019,Z2454,Z2454⟩,⟨Z3517,Z6841,Z3517,Z3517⟩⟩,⟨⟨(R Z485 u26 26),(R Z4852 u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1809,(R Z5596 u93 93),Z1809,Z1809⟩,⟨Z2680,(R (R Z6174 u82 82) u85 85),Z2680,Z2680⟩,⟨Z3725,(R Z7010 u70 70),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z761 15),(R Z4989 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2056 u36 36),(R Z5740 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2958 113),(R Z6387 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4004 u93 93),(R (R Z7207 u82 82) u88 88),(R Z4004 u93 93),(R Z4004 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4515 u36 36) u96 96) u100 100),(R (R Z7538 u88 88) u122 122),(R u1 Z91 1)⟩,⟨(R (R Z1179 u85 85) u88 88),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2295,Z5835,Z2295,Z2295⟩,⟨(R u127 Z3296 127),(R Z6727 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4746 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5309 u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2524 49),(R (R Z6047 u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,(R (R Z6901 u70 70) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z557 79),(R Z4873 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1918 u102 102),(R Z5619 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6207 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3763,(R Z7050 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2108,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4072 u76 76),(R Z7234 u82 82),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4564 u36 36) u100 100),(R Z7577 u122 122),(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R (R Z5192 u78 78) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,(R Z5872 u126 126),Z2345,Z2345⟩,⟨Z3372,(R Z6752 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z379,(R Z4801 u93 93),Z379,Z379⟩,⟨(R Z1630 u30 30),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2541,(R Z6079 u70 70),Z2541,Z2541⟩,⟨Z3632,(R Z6924 u70 70),Z3632,Z3632⟩⟩,⟨⟨Z676,(R Z4903 u126 126),Z676,Z676⟩,⟨Z1977,(R (R (R Z5662 u93 93) u96 96) u126 126),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6254,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3843,(R (R Z7094 u88 88) u122 122),Z3843,Z3843⟩⟩,⟨⟨Z960,(R Z5032 u76 76),Z960,Z960⟩,⟨(R u44 Z2139 44),(R (R Z5774 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6547,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,⟨(R (R Z4118 u76 76) u126 126),(R Z7307 u88 88),(R (R Z4118 u76 76) u126 126),(R (R Z4118 u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4334 u102 102),(R (R (R Z7410 u85 85) u88 88) u122 122),(R u65 Z22 65)⟩,⟨Z983,(R Z5068 u78 78),Z983,Z983⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5796 u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3239 63),Z6614,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4636,Z7670,(R u65 Z233 65)⟩,⟨Z1367,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1367,Z1367⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5990,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3462,(R Z6794 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z446 65),(R Z4837 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5486,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),Z6146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3686,(R Z6975 u70 70),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2033,(R (R Z5719 u96 96) u102 102),Z2033,Z2033⟩,⟨(R Z2910 u88 88),(R Z6362 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3895,(R (R Z7174 u82 82) u88 88),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4464,(R Z7508 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5139 u78 78) u96 96) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2245 44),(R (R Z5813 u102 102) u126 126),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3264,(R Z6672 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z315 15),(R Z4726 u126 126),(R Z7767 u122 122),(R u15 Z315 15)⟩,⟨Z1403,(R Z5279 u102 102),Z1403,Z1403⟩,⟨Z2478,(R Z6027 u122 122),Z2478,Z2478⟩,⟨Z3540,(R Z6862 u122 122),Z3540,Z3540⟩⟩,⟨⟨Z512,(R Z4857 u96 96),Z512,Z512⟩,⟨(R Z1815 u100 100),(R Z5605 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2691,(R (R Z6179 u82 82) u88 88),Z2691,Z2691⟩,⟨Z3732,(R Z7018 u70 70),Z3732,Z3732⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4993 u76 76) u93 93) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2076,(R (R Z5746 u96 96) u126 126),Z2076,Z2076⟩,⟨(R Z2987 u26 26),(R (R Z6398 u88 88) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨(R (R Z4012 u36 36) u100 100),(R (R Z7212 u82 82) u88 88),(R (R Z4012 u36 36) u100 100),(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4522 u96 96),(R (R Z7545 u88 88) u122 122),(R u1 Z102 1)⟩,⟨Z1189,(R (R Z5160 u78 78) u102 102),Z1189,Z1189⟩,⟨Z2317,Z5843,Z2317,Z2317⟩,⟨Z3318,Z6735,Z3318,Z3318⟩⟩,⟨⟨Z359,(R (R Z4750 u76 76) u126 126),Z359,Z359⟩,⟨(R Z1471 u30 30),Z5439,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2528 113),(R Z6062 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3589,(R (R Z6907 u70 70) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u44 Z580 44),Z4879,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1925,(R (R Z5624 u102 102) u126 126),Z1925,Z1925⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6219 u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3774,(R (R Z7068 u85 85) u88 88),Z3774,Z3774⟩⟩,⟨⟨Z917,(R (R (R Z5018 u36 36) u76 76) u100 100),Z917,Z917⟩,⟨Z2115,(R (R Z5762 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u127 Z3062 127),Z6483,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7249 u82 82),(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4572 u36 36) u100 100),(R Z7604 u122 122),(R Z164 u36 36)⟩,⟨(R u90 Z1271 90),(R (R Z5212 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,Z5943,Z2351,Z2351⟩,⟨Z3392,(R Z6757 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z401 u70 70),Z4805,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6090 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3639,(R (R Z6937 u70 70) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2001,(R (R (R Z5669 u36 36) u93 93) u100 100),Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6266,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3854,Z7111,Z3854,Z3854⟩⟩,⟨⟨Z966,(R Z5040 u76 76),Z966,Z966⟩,⟨Z2146,(R (R (R Z5778 u36 36) u100 100) u126 126),Z2146,Z2146⟩,⟨(R u63 Z3125 63),Z6558,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R (R (R Z4150 u36 36) u78 78) u100 100),(R Z7317 u88 88),(R (R (R Z4150 u36 36) u78 78) u100 100),(R (R (R Z4150 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4356,(R Z7453 u85 85),(R u65 Z26 65)⟩,⟨Z987,(R (R Z5091 u78 78) u96 96),Z987,Z987⟩,⟨(R u44 Z2191 44),(R (R Z5801 u102 102) u126 126),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3250 127),Z6620,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z256,Z4652,Z7734,Z256⟩,⟨Z1376,(R Z5265 u96 96),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,(R Z6802 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z452 65),(R Z4842 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1783,Z5504,Z1783,Z1783⟩,⟨Z2647,Z6158,Z2647,Z2647⟩,⟨Z3692,(R Z6993 u70 70),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z752 79),(R Z4963 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2040,(R (R (R Z5724 u96 96) u102 102) u126 126),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R Z6370 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3976 u76 76),(R Z7185 u82 82),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4478 u93 93) u102 102),(R Z7523 u88 88),(R u1 Z43 1)⟩,⟨Z1049,(R (R (R (R Z5148 u36 36) u78 78) u100 100) u102 102),Z1049,Z1049⟩,⟨(R u44 Z2252 44),Z5817,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3268 63),(R Z6700 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4738 u76 76),(R Z7802 u122 122),(R u79 Z328 79)⟩,⟨Z1413,(R (R Z5284 u102 102) u126 126),Z1413,Z1413⟩,⟨(R Z2503 u108 108),(R Z6032 u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3547,(R Z6880 u122 122),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4861 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1885,(R (R Z5609 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2698 u100 100),(R Z6194 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3738,(R Z7031 u70 70),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2080 u102 102),(R Z5750 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2991 u26 26),Z6416,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z4024,(R Z7218 u82 82),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4542 u96 96),(R (R Z7551 u88 88) u122 122),(R u65 Z115 65)⟩,⟨Z1199,(R (R (R Z5164 u78 78) u102 102) u126 126),Z1199,Z1199⟩,⟨Z2327,Z5855,Z2327,Z2327⟩,⟨Z3325,Z6741,Z3325,Z3325⟩⟩,⟨⟨Z367,(R Z4764 u78 78),Z367,Z367⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5443 u93 93) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6068 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3613,(R (R Z6911 u70 70) u82 82),Z3613,Z3613⟩⟩,⟨⟨Z586,Z4890,Z586,Z586⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R (R Z6230 u82 82) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3800,(R Z7083 u88 88),Z3800,Z3800⟩⟩,⟨⟨Z939,(R (R Z5022 u76 76) u102 102),Z939,Z939⟩,⟨Z2125,(R (R Z5766 u36 36) u100 100),Z2125,Z2125⟩,⟨Z3086,Z6534,Z3086,Z3086⟩,⟨(R Z4092 u76 76),(R (R Z7256 u82 82) u122 122),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4578 u36 36) u100 100),Z7644,Z173⟩,⟨(R u90 Z1317 90),Z5219,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2359,Z5958,Z2359,Z2359⟩,⟨Z3412,(R (R Z6763 u82 82) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4810,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5465 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6099 u70 70) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3645,(R (R Z6951 u70 70) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2007,(R Z5705 u93 93),Z2007,Z2007⟩,⟨(R Z2880 u54 54),Z6280,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3873,Z7130,Z3873,Z3873⟩⟩,⟨⟨Z971,(R Z5047 u76 76),Z971,Z971⟩,⟨(R u44 Z2150 44),(R (R (R Z5782 u36 36) u100 100) u126 126),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3140 63),(R Z6567 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4168 u78 78),Z7340,(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4210 u96 96),Z7362,(R u1 Z9 1)⟩,⟨Z976,(R (R Z5055 u76 76) u126 126),Z976,Z976⟩,⟨Z2155,(R (R (R Z5787 u36 36) u100 100) u126 126),Z2155,Z2155⟩,⟨(R (R Z3201 u30 30) u54 54),Z6591,(R (R Z3201 u30 30) u54 54),(R (R Z3201 u30 30) u54 54)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4594 u102 102),(R Z7651 u122 122),(R (R Z191 u76 76) u100 100)⟩,⟨Z1343,(R Z5238 u102 102),Z1343,Z1343⟩,⟨Z2365,Z5966,Z2365,Z2365⟩,⟨Z3451,(R Z6778 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4828 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1733 u36 36),(R (R Z5470 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6115 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3663,(R Z6959 u70 70),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4928 u76 76) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2016,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2016,Z2016⟩,⟨(R Z2885 u54 54),(R Z6310 u85 85),(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3879,(R Z7144 u122 122),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4422 u93 93),(R Z7497 u88 88),(R u65 Z31 65)⟩,⟨Z1005,(R Z5100 u78 78),Z1005,Z1005⟩,⟨Z2235,(R (R Z5806 u102 102) u126 126),Z2235,Z2235⟩,⟨(R u127 Z3256 127),Z6639,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4690 u126 126),Z7750,(R Z270 u22 22)⟩,⟨Z1392,(R (R Z5270 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,Z6825,Z3496,Z3496⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1789 u36 36),(R (R Z5587 u93 93) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),(R Z6168 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3703,(R Z7002 u70 70),Z3703,Z3703⟩⟩,⟨⟨Z758,(R (R (R Z4981 u36 36) u76 76) u100 100),Z758,Z758⟩,⟨(R Z2051 u36 36),(R Z5735 u96 96),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2953 113),(R Z6378 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3998,(R (R Z7203 u82 82) u88 88),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4506 u93 93),(R (R Z7530 u88 88) u122 122),(R u65 Z70 65)⟩,⟨Z1154,(R (R (R Z5153 u36 36) u78 78) u100 100),Z1154,Z1154⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5830,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3273 63),(R (R Z6717 u70 70) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4743 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1424 90),(R Z5306 u126 126),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2514 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3572,(R Z6891 u70 70),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4866 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1911,(R (R Z5615 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3759,(R Z7043 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5010 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z6454,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4044,(R Z7229 u82 82),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7568,(R u65 Z127 65)⟩,⟨(R Z1208 u22 22),(R Z5187 u78 78),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2339,Z5869,Z2339,Z2339⟩,⟨Z3352,(R (R Z6749 u82 82) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z376,(R Z4775 u102 102),Z376,Z376⟩,⟨(R Z1627 u30 30),(R Z5451 u93 93),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6075 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3618,(R Z6920 u70 70),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z657 79),Z4899,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1942,(R (R Z5659 u93 93) u96 96),Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6244,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3831,(R Z7089 u88 88),Z3831,Z3831⟩⟩,⟨⟨Z950,(R (R (R Z5028 u76 76) u102 102) u126 126),Z950,Z950⟩,⟨Z2136,(R (R Z5771 u36 36) u100 100),Z2136,Z2136⟩,⟨(R (R Z3118 u108 108) u122 122),Z6542,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,⟨(R Z4106 u76 76),(R (R Z7271 u82 82) u122 122),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4250 u126 126),(R (R Z7402 u85 85) u88 88),(R u65 Z19 65)⟩,⟨Z980,(R (R (R Z5063 u36 36) u78 78) u100 100),Z980,Z980⟩,⟨Z2171,(R Z5791 u102 102),Z2171,Z2171⟩,⟨(R u63 Z3235 63),Z6602,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4610 u102 102),Z7660,(R u1 Z200 1)⟩,⟨Z1361,(R (R Z5247 u93 93) u96 96),Z1361,Z1361⟩,⟨Z2375,(R Z5975 u88 88),Z2375,Z2375⟩,⟨Z3456,(R Z6786 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z437 65),Z4834,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1737,(R Z5478 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2624 113),Z6140,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3680,(R Z6972 u70 70),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z744 79),(R Z4953 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2029,Z2029⟩,⟨(R u118 Z2896 118),(R (R Z6347 u85 85) u122 122),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3884,(R Z7162 u122 122),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4434 u102 102),(R Z7503 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5124 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2240 u108 108),(R (R Z5810 u102 102) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3260 127),Z6660,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4710,(R Z7758 u122 122),(R u15 Z305 15)⟩,⟨Z1400,(R (R Z5274 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u44 Z2465 44),Z6020,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3519,Z6845,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z495 90),(R Z4853 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1812 u100 100),(R (R (R Z5598 u36 36) u96 96) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R (R Z6175 u82 82) u85 85),Z2682,Z2682⟩,⟨Z3726,(R Z7012 u70 70),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4990 u76 76) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2064,(R Z5741 u96 96),Z2064,Z2064⟩,⟨(R Z2961 u122 122),(R Z6388 u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨(R Z4006 u96 96),(R (R Z7208 u82 82) u88 88),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7539 u88 88),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),(R (R Z5157 u78 78) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,(R Z5836 u126 126),Z2300,Z2300⟩,⟨(R u127 Z3298 127),(R Z6731 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z353,(R Z4747 u76 76),Z353,Z353⟩,⟨Z1464,(R Z5431 u93 93),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z6050 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3582,(R (R (R Z6903 u70 70) u82 82) u88 88),Z3582,Z3582⟩⟩,⟨⟨(R Z562 u76 76),(R Z4874 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1919 u102 102),(R Z5620 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6210 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3764,(R (R Z7052 u82 82) u122 122),Z3764,Z3764⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2110,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z6466,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z4074 u76 76) u93 93),(R Z7235 u82 82),(R (R Z4074 u76 76) u93 93),(R (R Z4074 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4566 u36 36) u100 100),Z7588,Z141⟩,⟨(R Z1260 u26 26),Z5209,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,Z5914,Z2347,Z2347⟩,⟨Z3375,(R Z6754 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z386,(R Z4802 u96 96),Z386,Z386⟩,⟨Z1631,(R (R Z5455 u96 96) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2543 49),(R Z6086 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3633,(R Z6925 u70 70),Z3633,Z3633⟩⟩,⟨⟨Z682,(R (R Z4906 u76 76) u78 78),Z682,Z682⟩,⟨Z1978,(R (R (R (R Z5663 u36 36) u93 93) u100 100) u102 102),Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3847,Z7108,Z3847,Z3847⟩⟩,⟨⟨Z961,(R Z5033 u76 76),Z961,Z961⟩,⟨(R u44 Z2140 44),(R (R Z5775 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3122 u108 108),Z6548,(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨(R Z4122 u78 78),(R Z7308 u88 88),(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4336 u102 102),(R Z7424 u85 85),(R u65 Z23 65)⟩,⟨Z984,(R Z5069 u78 78),Z984,Z984⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5797 u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3247 63),Z6616,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4638,(R Z7672 u122 122),(R u65 Z238 65)⟩,⟨Z1369,(R (R Z5259 u96 96) u102 102),Z1369,Z1369⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5994,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3463,(R Z6796 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4838 u93 93) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1762 u100 100),(R Z5487 u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3688,(R Z6978 u70 70),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4957 u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2034,(R (R Z5721 u96 96) u102 102),Z2034,Z2034⟩,⟨Z2912,(R Z6363 u88 88),Z2912,Z2912⟩,⟨(R Z3927 u93 93),(R Z7176 u82 82),(R Z3927 u93 93),(R Z3927 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4466 u126 126),(R Z7509 u88 88),(R u1 Z40 1)⟩,⟨Z1037,(R (R Z5144 u78 78) u96 96),Z1037,Z1037⟩,⟨(R u44 Z2246 44),(R Z5814 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3265 63),Z6691,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4730 u126 126),Z7769,(R u15 Z317 15)⟩,⟨Z1404,(R Z5281 u102 102),Z1404,Z1404⟩,⟨Z2494,(R Z6028 u122 122),Z2494,Z2494⟩,⟨Z3543,Z6865,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4858 u96 96) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1817,(R Z5606 u96 96),Z1817,Z1817⟩,⟨(R Z2694 u100 100),(R Z6182 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3733,(R Z7019 u70 70),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4999 u76 76) u93 93),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5747 u96 96),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2988 u26 26),(R (R Z6399 u88 88) u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨(R Z4014 u102 102),(R (R (R Z7214 u82 82) u88 88) u122 122),(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4526 u96 96),(R Z7546 u88 88),(R u1 Z103 1)⟩,⟨Z1190,(R (R Z5161 u78 78) u102 102),Z1190,Z1190⟩,⟨Z2318,Z5845,Z2318,Z2318⟩,⟨Z3320,Z6736,Z3320,Z3320⟩⟩,⟨⟨Z363,(R Z4755 u78 78),Z363,Z363⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z6063 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3591,(R (R Z6908 u70 70) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u44 Z581 44),Z4881,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1926,Z5628,Z1926,Z1926⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u126 126),(R Z6220 u82 82),(R (R u118 (R Z2800 u102 102) 118) u126 126),(R (R u118 (R Z2800 u102 102) 118) u126 126)⟩,⟨Z3793,(R Z7073 u85 85),Z3793,Z3793⟩⟩,⟨⟨Z922,(R (R (R Z5019 u36 36) u76 76) u100 100),Z922,Z922⟩,⟨Z2116,(R (R Z5763 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u127 Z3063 127),(R Z6490 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7250 u82 82),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4574 u36 36) u100 100),(R Z7611 u122 122),(R Z165 u36 36)⟩,⟨Z1277,(R Z5213 u102 102),Z1277,Z1277⟩,⟨Z2352,(R Z5954 u70 70),Z2352,Z2352⟩,⟨Z3395,(R Z6758 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4806,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6091 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3641,(R (R Z6947 u70 70) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4912 u76 76) u78 78) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2002,(R (R (R Z5670 u36 36) u93 93) u100 100),Z2002,Z2002⟩,⟨Z2855,Z6270,Z2855,Z2855⟩,⟨Z3861,Z7114,Z3861,Z3861⟩⟩,⟨⟨Z967,(R Z5042 u76 76),Z967,Z967⟩,⟨(R u44 Z2147 44),(R (R Z5779 u36 36) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3126 63),Z6559,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R (R (R Z4152 u36 36) u78 78) u100 100),(R (R Z7319 u88 88) u122 122),(R (R (R Z4152 u36 36) u78 78) u100 100),(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4362,(R Z7491 u88 88),(R u65 Z27 65)⟩,⟨Z988,(R (R (R Z5092 u36 36) u78 78) u100 100),Z988,Z988⟩,⟨(R u44 Z2197 44),(R Z5802 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3251 127),(R Z6627 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z258,Z4660,Z7741,Z258⟩,⟨Z1382,(R Z5266 u96 96),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6002,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R Z6803 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z459,(R Z4843 u93 93),Z459,Z459⟩,⟨Z1785,(R Z5505 u126 126),Z1785,Z1785⟩,⟨Z2665,Z6159,Z2665,Z2665⟩,⟨Z3696,(R Z6994 u70 70),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z753 79),(R Z4964 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2044,(R Z5727 u96 96),Z2044,Z2044⟩,⟨(R u49 Z2927 49),(R Z6371 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨(R Z3978 u78 78),(R (R (R Z7188 u82 82) u85 85) u88 88),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4482 u93 93),(R Z7524 u88 88),(R u1 Z44 1)⟩,⟨Z1129,(R (R (R Z5149 u36 36) u78 78) u100 100),Z1129,Z1129⟩,⟨(R u44 Z2254 44),Z5821,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3269 63),(R Z6706 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4739 u76 76) u93 93),(R Z7807 u122 122),(R u79 Z331 79)⟩,⟨Z1414,Z5288,Z1414,Z1414⟩,⟨(R Z2505 u108 108),(R (R Z6034 u70 70) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3553,(R Z6882 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4862 u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1893,(R (R Z5610 u36 36) u100 100),Z1893,Z1893⟩,⟨(R Z2699 u100 100),(R Z6195 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3739,(R (R Z7033 u70 70) u122 122),Z3739,Z3739⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2081 u100 100),(R (R Z5751 u96 96) u126 126),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,Z6436,Z3018,Z3018⟩,⟨Z4034,(R Z7219 u82 82),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4546 u96 96),(R (R Z7556 u88 88) u122 122),(R u65 Z116 65)⟩,⟨Z1200,(R Z5167 u78 78),Z1200,Z1200⟩,⟨Z2328,Z5858,Z2328,Z2328⟩,⟨Z3326,Z6744,Z3326,Z3326⟩⟩,⟨⟨Z369,(R Z4766 u78 78),Z369,Z369⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5444 u36 36) u93 93) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6070 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3614,(R (R Z6913 u70 70) u82 82),Z3614,Z3614⟩⟩,⟨⟨Z618,Z4891,Z618,Z618⟩,⟨Z1933,(R Z5651 u126 126),Z1933,Z1933⟩,⟨(R u63 Z2821 63),(R (R Z6231 u82 82) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3823,(R Z7085 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z940,(R (R Z5023 u76 76) u102 102),Z940,Z940⟩,⟨Z2131,(R (R (R Z5767 u36 36) u100 100) u126 126),Z2131,Z2131⟩,⟨(R u44 Z3087 44),Z6536,(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨(R Z4096 u76 76),(R Z7257 u82 82),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4579 u36 36) u100 100),Z7645,Z179⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5221 u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2361,Z5959,Z2361,Z2361⟩,⟨Z3417,(R Z6765 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5466 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6102 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3647,(R (R Z6952 u70 70) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z728 15),(R Z4924 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2009,(R (R Z5707 u93 93) u126 126),Z2009,Z2009⟩,⟨(R Z2881 u54 54),Z6282,(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3874,Z7131,Z3874,Z3874⟩⟩,⟨⟨Z972,(R Z5049 u76 76),Z972,Z972⟩,⟨(R u44 Z2151 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3162 127),(R Z6568 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4178 u78 78),Z7354,(R Z4178 u78 78),(R Z4178 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25929 ok25929)
